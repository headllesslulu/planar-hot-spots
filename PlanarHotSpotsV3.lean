import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Data.Complex.FiniteDimensional
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Planar hot spots without boundary regularity, revision 3

Lean 4.19.0 with mathlib v4.19.0. Partial PDE formalization.
Physical.Minimizer.comparisonOfMinimum builds the comparison record. The main
pointwise and boundary-layer theorems still require analytic inputs.
See Physical.Minimizer, Physical.Chart, Physical.Potential,
Physical.Attained.regular and Physical.Transported.Tests for their exact scope.
-/




/-!
# Pointwise algebra for two comparison fields on the disk

We use the conventions of Deng, Jiang and Yang, Section 3, in the flat case.
The derivative input T represents ∂P after differentiating the three fields.
All identities here are finite-dimensional. They do not assume or certify
existence of the splitting, integration by parts, or an analytic estimate.
-/

namespace HotSpots.Disk

open Complex
open scoped ComplexConjugate

/-- The two boundary extensions differ from the linear multipliers by
multiples of the boundary defining function. -/
theorem extension_identities (z P Q : ℂ) :
    z ^ 2 * P + Q = z * (z * P + conj z * Q) + (1 - (normSq z : ℂ)) * Q ∧
    P + conj z ^ 2 * Q = conj z * (z * P + conj z * Q) + (1 - (normSq z : ℂ)) * P := by
  rw [← mul_conj]
  constructor <;> ring

/-- The mass contribution to the two-multiplier identity. -/
theorem mass_identity (z P Q : ℂ) :
    normSq (z ^ 2 * P + Q) + normSq (P + conj z ^ 2 * Q) -
      2 * normSq (z * P + conj z * Q) =
    (1 - normSq z) ^ 2 * (normSq P + normSq Q) := by
  apply ofReal_injective
  simp only [ofReal_add, ofReal_mul, ofReal_sub, ofReal_pow, ofReal_one,
    ofReal_ofNat, ← mul_conj, map_add, map_mul, map_pow, starRingEnd_self_apply]
  ring

/-- The derivative contribution before integration by parts. -/
theorem derivative_identity (z P T : ℂ) :
    normSq (2 * z * P + z ^ 2 * T) + normSq T - 2 * normSq (P + z * T) =
    (1 - normSq z) ^ 2 * normSq T -
      4 * (1 - normSq z) * (z * T * conj P).re + (4 * normSq z - 2) * normSq P := by
  apply ofReal_injective
  simp only [ofReal_add, ofReal_mul, ofReal_sub, ofReal_pow, ofReal_one,
    ofReal_ofNat, ← mul_conj, re_eq_add_conj, map_add, map_mul, map_pow, map_ofNat,
    starRingEnd_self_apply]
  ring

/-- The defect in the Cauchy bound is itself a squared modulus. -/
theorem cauchy_defect (z P Q : ℂ) :
    2 * normSq z * (normSq P + normSq Q) - normSq (z * P + conj z * Q) =
      normSq (z * P - conj z * Q) := by
  apply ofReal_injective
  simp only [ofReal_add, ofReal_mul, ofReal_sub, ofReal_ofNat, ← mul_conj,
    map_add, map_mul, map_sub, starRingEnd_self_apply]
  ring

theorem cauchy_bound (z P Q : ℂ) :
    normSq (z * P + conj z * Q) ≤ 2 * normSq z * (normSq P + normSq Q) := by
  rw [← sub_nonneg, cauchy_defect]
  exact normSq_nonneg _

/-- Passage from the two complex extensions to cosine and sine multipliers. -/
theorem multiplier_average (a b : ℂ) :
    normSq ((a + b) / 2) + normSq ((a - b) / (2 * I)) =
      (normSq a + normSq b) / 2 := by
  have h : normSq (a + b) + normSq (a - b) = 2 * (normSq a + normSq b) := by
    apply ofReal_injective
    simp only [ofReal_add, ofReal_mul, ofReal_ofNat, ← mul_conj, map_add, map_sub]
    ring
  rw [normSq_div, normSq_div, normSq_mul, normSq_I, mul_one, normSq_ofNat,
    ← add_div, h]
  ring

/-- Scalar estimate for any nonnegative potential with a prescribed upper bound. -/
theorem weighted_bound (z P Q : ℂ) (d m σ : ℝ) (hm : 0 ≤ m) (hσ : d ^ 2 * m ≤ σ) :
    d ^ 2 * m ^ 2 * normSq (z * P + conj z * Q) / 2 ≤
      σ * normSq z * m * (normSq P + normSq Q) := by
  have h := mul_le_mul_of_nonneg_left (cauchy_bound z P Q)
    (mul_nonneg (sq_nonneg d) (sq_nonneg m))
  have k := mul_le_mul_of_nonneg_right hσ
    (mul_nonneg (mul_nonneg (normSq_nonneg z) hm)
      (add_nonneg (normSq_nonneg P) (normSq_nonneg Q)))
  linarith only [h, k]

theorem weighted_bound_disk (z P Q : ℂ) (d m : ℝ) (hm : 0 ≤ m)
    (hc : d ^ 2 * m ≤ 28 / 33) :
    d ^ 2 * m ^ 2 * normSq (z * P + conj z * Q) / 2 ≤
      (28 / 33) * normSq z * m * (normSq P + normSq Q) :=
  weighted_bound z P Q d m (28 / 33) hm hc

/-- After clearing the singular radial factor, the disk cap leaves the
coefficient 5/132 in the two-multiplier comparison. -/
theorem disk_deficit (z P Q : ℂ) (d m : ℝ) (hm : 0 ≤ m)
    (hc : d ^ 2 * m ≤ 28 / 33) :
    (d ^ 2 * m ^ 2 * normSq (z * P + conj z * Q) / 2 -
      normSq z * m * (normSq P + normSq Q)) / 2 ≤
        -(5 / 132) * m * normSq (z * P + conj z * Q) := by
  linarith only [weighted_bound_disk z P Q d m hm hc,
    mul_le_mul_of_nonneg_left (cauchy_bound z P Q) hm]

end HotSpots.Disk


namespace HotSpots

/-- The radial test has decreasing squared differential on the disk,
in the variable x = radius². -/
theorem radial_decreases {x y : ℝ} (h : x ≤ y) (hy : y ≤ 1) :
    2 - 8/3*y + 10/9*y^2 ≤ 2 - 8/3*x + 10/9*x^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2 - x - y by linarith)]

theorem radial_ratio :
    ((2 - 8/3/2 + 10/9/3) : ℝ) = 112/33 * (1/2 - 2/3/3 + 1/9/4) := by
  norm_num

/-- Convert the two integration by parts and Poincaré estimates into
a nonnegative field energy. The inputs are scalar norms. -/
theorem field_energy {x y dx dy g h μ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hμ : 0 < μ)
    (h1 : x^2 ≤ dx * g) (h2 : y^2 ≤ dy * h)
    (hg : μ * g^2 ≤ x^2) (hh : μ * h^2 ≤ y^2) :
    0 ≤ dx^2 + dy^2 - μ*(x^2 + y^2) := by
  have aux : ∀ a b c : ℝ, 0 ≤ a →
      a^2 ≤ b*c → μ*c^2 ≤ a^2 → μ*a^2 ≤ b^2 := by
    intro a b c ha hi hj
    have hsq := pow_le_pow_left₀ (sq_nonneg _) hi 2
    have haux : μ*(a^2)^2 ≤ b^2*a^2 := calc
      _ ≤ μ*(b*c)^2 := mul_le_mul_of_nonneg_left hsq hμ.le
      _ = b^2*(μ*c^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hj (sq_nonneg _)
    rcases ha.eq_or_lt with he|he
    · rw [← he]
      simpa using sq_nonneg b
    · apply le_of_mul_le_mul_right _ (pow_pos he 2)
      nlinarith only [haux]
  linarith [aux x dx g hx h1 hg, aux y dy h hy h2 hh]

/-- Adding a fixed squared component cannot increase a distance on the
nonnegative real half-line. -/
theorem lift_norm {x y j a b s : ℝ} (hx : 0 ≤ x) (_hy : 0 ≤ y)
    (hj : 0 ≤ j) (_ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s)
    (h1 : a^2 = x^2 + j) (h2 : y^2 + j ≤ b^2) (h : x ≤ y + s) :
    a ≤ b + s := by
  have hby : y ≤ b := by nlinarith
  have hq := pow_le_pow_left₀ hx h 2
  nlinarith [mul_le_mul_of_nonneg_right hby hs]

/-- The five error terms come from U = F - cV and Y = X + Z.
All letters here denote norms except j, the nonnegative mass increment. -/
theorem two_norms {N s j m t mx tx my ty : ℝ}
    (hN : 0 < N) (hs : 0 ≤ s) (hj : 0 ≤ j)
    (hm : 0 ≤ m) (ht : 0 ≤ t) (hmx : 0 ≤ mx) (_htx : 0 ≤ tx)
    (h1 : N ≤ m+s) (h2 : t ≤ N+s)
    (hmass : mx^2 = m^2 + j) (hgrad : tx^2 ≤ t^2 + 28/33*j)
    (h3 : mx ≤ my+s) (h4 : ty ≤ tx+2*s) (hcmp : my ≤ ty) :
    Real.sqrt (N^2+j) ≤ Real.sqrt (N^2+28/33*j) + 5*s := by
  have hleft := lift_norm hN.le hm hj (Real.sqrt_nonneg _) hmx hs
    (Real.sq_sqrt (by positivity : 0 ≤ N^2+j)) (le_of_eq hmass.symm) h1
  have hright := lift_norm ht hN.le (by positivity : 0 ≤ 28/33*j)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hs (Real.sq_sqrt (by positivity))
    (le_of_eq (Real.sq_sqrt (by positivity)).symm) h2
  have htx' : tx ≤ Real.sqrt (t^2+28/33*j) := by
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ t^2+28/33*j),
      Real.sqrt_nonneg (t^2+28/33*j)]
  linarith

/-- Exact scalar conclusion, including the case s = 0. -/
theorem quantitative {N s D j : ℝ}
    (hN : 0 < N) (hs : 0 ≤ s) (hD : 0 ≤ D) (hj : 0 ≤ j)
    (hcap : D ≤ N^2)
    (hroot : Real.sqrt D ≤ 2 * Real.sqrt j + s)
    (hcmp : Real.sqrt (N^2+j) ≤ Real.sqrt (N^2+28/33*j) + 5*s) :
    D ≤ 300*s*N := by
  let a := Real.sqrt (N^2+j)
  let b := Real.sqrt (N^2+28/33*j)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have ha2 : a^2 = N^2+j := Real.sq_sqrt (by positivity)
  have hb2 : b^2 = N^2+28/33*j := Real.sq_sqrt (by positivity)
  have hba : b ≤ a := by nlinarith
  have hab : a-b ≤ 5*s := by change a ≤ b + 5*s at hcmp; linarith
  have hj' : j ≤ 66*s*a := by
    nlinarith only [ha2, hb2, mul_le_mul_of_nonneg_right hab (add_nonneg ha hb),
      mul_le_mul_of_nonneg_left hba hs]
  by_contra! hbad
  have hsmall : 300*s < N := by
    apply lt_of_mul_lt_mul_right _ hN.le
    nlinarith
  have hjN : 89*j*N < 22*D*N := by
    have hbound : 2*N*a ≤ 2*N^2+j := by nlinarith [sq_nonneg (a-N)]
    nlinarith only [mul_le_mul_of_nonneg_right hj' hN.le,
      mul_le_mul_of_nonneg_left hbound hs, mul_le_mul_of_nonneg_right hsmall.le hj,
      mul_lt_mul_of_pos_right hbad hN]
  have hjD : 89*j < 22*D := lt_of_mul_lt_mul_right hjN hN.le
  have hd := Real.sq_sqrt hD
  have hr : Real.sqrt D ≤ N := by nlinarith
  have hr' : 0 < Real.sqrt D := by
    nlinarith [Real.sqrt_nonneg D]
  have hs' : 300*s < Real.sqrt D := by
    apply lt_of_mul_lt_mul_right _ hr'.le
    nlinarith [mul_le_mul_of_nonneg_left hr hs]
  have hratio : 299*Real.sqrt D ≤ 600*Real.sqrt j := by linarith
  nlinarith only [hd, Real.sq_sqrt hj, hjD, hD, pow_le_pow_left₀ (by positivity) hratio 2]

/-- Recover the physical gradient bound after undoing the disk coordinates. -/
theorem physical_bound {μ N a s D u I : ℝ}
    (hμ : 0 < μ) (hu : 0 < u) (he : N = μ*u/2) (hj : D = μ*I/4)
    (hs : s = 5/3*a) (hc : D ≤ 300*s*N) : I/(1000*u) ≤ a := by
  apply (div_le_iff₀ (by positivity : 0 < 1000*u)).mpr
  apply le_of_mul_le_mul_left _ hμ
  rw [he, hj, hs] at hc
  nlinarith only [hc]

/-- End-to-end scalar implication, from the norm identities and estimates
to the positive physical lower bound. These premises encode integral facts
established analytically in Sections 2–5. This theorem concerns real numbers. -/
theorem interior_estimate
    {μ N u a s I D j m t mx tx my ty : ℝ}
    (hμ : 0 < μ) (hu : 0 < u) (ha : 0 ≤ a) (hI : 0 < I)
    (hN : N = μ*u/2) (hs : s = 5/3*a) (hD : D = μ*I/4)
    (hcap : D ≤ N^2) (hj : 0 ≤ j)
    (hm : 0 ≤ m) (ht : 0 ≤ t) (hmx : 0 ≤ mx) (htx : 0 ≤ tx)
    (h1 : N ≤ m+s) (h2 : t ≤ N+s)
    (hmass : mx^2 = m^2 + j) (hgrad : tx^2 ≤ t^2 + 28/33*j)
    (h3 : mx ≤ my+s) (h4 : ty ≤ tx+2*s) (hcmp : my ≤ ty)
    (hroot : Real.sqrt D ≤ 2 * Real.sqrt j + s) :
    I/(1000*u) ≤ a ∧ 0 < a := by
  have posN : 0 < N := by rw [hN]; positivity
  have nns : 0 ≤ s := by rw [hs]; positivity
  have nnD : 0 ≤ D := by rw [hD]; positivity
  have hab := two_norms posN nns hj hm ht hmx htx h1 h2 hmass hgrad h3 h4 hcmp
  have hc := quantitative posN nns nnD hj hcap hroot hab
  have hl := physical_bound hμ hu hN hD hs hc
  exact ⟨hl, lt_of_lt_of_le (by positivity) hl⟩

end HotSpots


/-!
## Weak divergence, curl, and the Neumann equation

S and Y denote the scalar and planar vector L² spaces. D and H are graphs
of the weak gradient on the zero-boundary and full test spaces. The
abstract results use the two Poincaré bounds, the orthogonality from
integration by parts, and the potential lemma as explicit hypotheses.
A dense-subspace argument avoids assuming a Poisson solver.
-/
namespace HotSpots.Flux

open scoped RealInnerProductSpace InnerProductSpace
open MeasureTheory

variable {S Y : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Integration by parts on zero-boundary tests. -/
def WeakDiv (D : Submodule ℝ (S × Y)) (W : Y) (d : S) : Prop :=
  ∀ p ∈ D, ⟪d, p.1⟫_ℝ + ⟪W, p.2⟫_ℝ = 0

/-- The curl equation on all tests incorporates vanishing tangential trace. -/
def WeakCurl (H : Submodule ℝ (S × Y)) (J : Y →ₗᵢ[ℝ] Y) (W : Y) (c : S) : Prop :=
  ∀ p ∈ H, ⟪c, p.1⟫_ℝ + ⟪W, J p.2⟫_ℝ = 0

/-- The eigenvalue equation with no boundary trace of the eigenfunction. -/
def Neumann (H : Submodule ℝ (S × Y)) (μ : ℝ) (u : S) (g : Y) : Prop :=
  (u,g) ∈ H ∧ ∀ p ∈ H, ⟪g,p.2⟫_ℝ = μ * ⟪u,p.1⟫_ℝ

/-- Rotate the Neumann gradient. Its divergence vanishes, its weak curl
is -μu, and it saturates the field inequality. -/
theorem rotated {D H : Submodule ℝ (S × Y)} {J : Y →ₗᵢ[ℝ] Y}
    {μ : ℝ} {u : S} {g : Y}
    (hperp : ∀ p ∈ D, ∀ q ∈ H, ⟪p.2,J q.2⟫_ℝ = 0)
    (hu : Neumann H μ u g) :
    WeakDiv D (J g) 0 ∧ WeakCurl H J (J g) ((-μ) • u) ∧
    ‖(-μ) • u‖^2 = μ * ‖J g‖^2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    have h : ⟪p.2,J g⟫_ℝ = 0 := hperp p hp (u,g) hu.1
    rw [inner_zero_left, zero_add, real_inner_comm, h]
  · intro p hp
    rw [real_inner_smul_left, J.inner_map_map, hu.2 p hp]
    ring
  · have h : ⟪g,g⟫_ℝ = μ * ⟪u,u⟫_ℝ := hu.2 (u,g) hu.1
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    rw [J.norm_map, h, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring

/-- The span of zero-boundary gradients and rotated free gradients. -/
def tests (D H : Submodule ℝ (S × Y)) (J : Y →ₗᵢ[ℝ] Y) : Submodule ℝ Y :=
  D.map (LinearMap.snd ℝ S Y) ⊔ H.map (J.toLinearMap.comp (LinearMap.snd ℝ S Y))

/-- The domain-specific primitive hypothesis says any divergence-free
L² field has a rotated potential in the full gradient graph. -/
def HasPotential (D H : Submodule ℝ (S × Y)) (J : Y →ₗᵢ[ℝ] Y) : Prop :=
  ∀ W : Y, WeakDiv D W 0 → ∃ q ∈ H, J q.2 = W

theorem dense_tests [CompleteSpace Y] {D H : Submodule ℝ (S × Y)}
    {J : Y →ₗᵢ[ℝ] Y} (hpot : HasPotential D H J) :
    (tests D H J).topologicalClosure = ⊤ := by
  apply Submodule.topologicalClosure_eq_top_iff.mpr
  apply (Submodule.eq_bot_iff _).mpr
  intro W hW
  have hp := ((tests D H J).mem_orthogonal' W).mp hW
  have hd : WeakDiv D W 0 := by
    intro p hm
    rw [inner_zero_left, zero_add]
    apply hp
    exact Submodule.mem_sup.mpr ⟨p.2, Submodule.mem_map.mpr ⟨p,hm,rfl⟩, 0, Submodule.zero_mem _, add_zero _⟩
  obtain ⟨q,hq,rfl⟩ := hpot W hd
  have hw : J q.2 ∈ tests D H J :=
    Submodule.mem_sup.mpr ⟨0, Submodule.zero_mem _, J q.2, Submodule.mem_map.mpr ⟨q,hq,rfl⟩, zero_add _⟩
  have hz := hp _ hw
  exact inner_self_eq_zero.mp hz

theorem young_pair {p d : S} {g W : Y} {μ : ℝ} (hμ : 0 < μ)
    (he : ⟪d,p⟫_ℝ + ⟪W,g⟫_ℝ = 0) (hp : μ * ‖p‖^2 ≤ ‖g‖^2) :
    2*μ*⟪W,g⟫_ℝ ≤ ‖d‖^2 + μ * ‖g‖^2 := by
  have h : ⟪W,g⟫_ℝ ≤ ‖d‖*‖p‖ := by
    rw [show ⟪W,g⟫_ℝ = -⟪d,p⟫_ℝ by linarith]
    exact le_trans (neg_le_abs _) (abs_real_inner_le_norm d p)
  nlinarith only [mul_le_mul_of_nonneg_left hp hμ.le,
    mul_le_mul_of_nonneg_left h hμ.le, sq_nonneg (‖d‖ - μ * ‖p‖)]

/-- Proof of the field bound by dual testing. The Neumann Poincaré
estimate is required only for a representative up to additive constants.
No decomposition of an input field with nonzero divergence is assumed. -/
theorem weak_energy [CompleteSpace Y] {D H : Submodule ℝ (S × Y)}
    {J : Y →ₗᵢ[ℝ] Y} {W : Y} {d c : S} {μ : ℝ}
    (hμ : 0 < μ) (hpot : HasPotential D H J)
    (hperp : ∀ p ∈ D, ∀ q ∈ H, ⟪p.2,J q.2⟫_ℝ = 0)
    (hD : ∀ p ∈ D, μ * ‖p.1‖^2 ≤ ‖p.2‖^2)
    (hH : ∀ q ∈ H, ∃ v ∈ H, v.2 = q.2 ∧ μ * ‖v.1‖^2 ≤ ‖v.2‖^2)
    (hd : WeakDiv D W d) (hc : WeakCurl H J W c) :
    μ * ‖W‖^2 ≤ ‖d‖^2 + ‖c‖^2 := by
  let A : Set Y := {g | 2*μ*⟪W,g⟫_ℝ ≤ ‖d‖^2 + ‖c‖^2 + μ*‖g‖^2}
  have closed : IsClosed A := by
    apply isClosed_le
    · exact continuous_const.mul (continuous_const.inner continuous_id)
    · exact continuous_const.add (continuous_const.mul (continuous_id.norm.pow 2))
  have incl : (tests D H J : Set Y) ⊆ A := by
    intro g hg
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hg
    obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp ha
    obtain ⟨q, hq, rfl⟩ := Submodule.mem_map.mp hb
    obtain ⟨v, hv, hveq, hvμ⟩ := hH q hq
    change 2*μ*⟪W,p.2+J q.2⟫_ℝ ≤ ‖d‖^2 + ‖c‖^2 + μ*‖p.2+J q.2‖^2
    rw [← hveq, inner_add_right]
    have hpyt : ‖p.2+J v.2‖^2 = ‖p.2‖^2 + ‖J v.2‖^2 := by
      simpa only [pow_two] using
        norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (hperp p hp v hv)
    rw [hpyt]
    have h₁ := young_pair hμ (hd p hp) (hD p hp)
    have h₂ := young_pair hμ (hc v hv) (by rw [J.norm_map]; exact hvμ)
    linarith only [h₁,h₂]
  have mem : W ∈ closure (tests D H J : Set Y) := by
    rw [← Submodule.topologicalClosure_coe, dense_tests hpot]
    exact Submodule.mem_top
  have hy : W ∈ A := closure_minimal incl closed mem
  change 2*μ*⟪W,W⟫_ℝ ≤ ‖d‖^2 + ‖c‖^2 + μ*‖W‖^2 at hy
  rw [real_inner_self_eq_norm_sq] at hy
  linarith only [hy]


/-- A weak multiplier lemma. A,B are actions of the scalar multipliers on
fields. The hypotheses on pa,pb and Da,Db are precisely the two Sobolev
product rules tested on a dense set. The formula for the new curl is
required only in weak pairing, so separate terms need not be in L². -/
theorem weak_multiplier {D H : Submodule ℝ (S × Y)} {J : Y →ₗᵢ[ℝ] Y}
    {W : Y} {d c k : S} (hd : WeakDiv D W d) (hc : WeakCurl H J W c)
    (A B : Y →ₗ[ℝ] Y) (ha : A.IsSymmetric) (hb : B.IsSymmetric)
    (hAJ : ∀ y, A (J y) = J (A y))
    (T : Set (S × Y)) (hdense : (H : Set (S × Y)) ⊆ closure T)
    (hprod : ∀ p ∈ T, ∃ pa ∈ H, ∃ pb ∈ D, ∃ Da Db : Y,
      pa.2 = A p.2 + Da ∧ pb.2 = B p.2 + Db ∧
      ⟪k,p.1⟫_ℝ = ⟪c,pa.1⟫_ℝ + ⟪d,pb.1⟫_ℝ + ⟪W,J Da⟫_ℝ + ⟪W,Db⟫_ℝ) :
    WeakCurl H J (A W + J (B W)) k := by
  let Z : Set (S × Y) := {p | ⟪k,p.1⟫_ℝ + ⟪A W + J (B W), J p.2⟫_ℝ = 0}
  have hz : IsClosed Z := by
    apply isClosed_eq _ continuous_const
    exact (continuous_const.inner continuous_fst).add
      (continuous_const.inner (J.continuous.comp continuous_snd))
  have sub : T ⊆ Z := by
    intro p hp
    obtain ⟨pa,hpa,pb,hpb,Da,Db,hda,hdb,hk⟩ := hprod p hp
    have ha' := hc pa hpa
    have hb' := hd pb hpb
    rw [hda,map_add,inner_add_right] at ha'
    rw [hdb,inner_add_right] at hb'
    change ⟪k,p.1⟫_ℝ + ⟪A W + J (B W), J p.2⟫_ℝ = 0
    rw [hk,inner_add_left,J.inner_map_map,ha W (J p.2),hAJ,hb W p.2]
    linarith only [ha',hb']
  exact fun _ hp => closure_minimal sub hz (hdense hp)

theorem curl_add {H : Submodule ℝ (S × Y)} {J : Y →ₗᵢ[ℝ] Y}
    {W R : Y} {c k : S} (hw : WeakCurl H J W c) (hr : WeakCurl H J R k) :
    WeakCurl H J (W+R) (c+k) := by
  intro p hp
  rw [inner_add_left,inner_add_left]
  linarith only [hw p hp, hr p hp]


/-!
### A planar implementation in actual L² spaces

Take ν to be area restricted to Ω for the usual interpretation. Compact
C² tests generate the Dirichlet graph. For the full graph we impose the
distributional gradient identity against compact C¹ vector fields.
-/
namespace Plane
noncomputable section

open Complex
variable (Ω : Set ℂ) (ν : Measure ℂ)

abbrev Scalar := Lp ℝ 2 ν
abbrev Field := Lp ℂ 2 ν
abbrev Pair := Scalar ν × Field ν

def rotate : Field ν →ₗᵢ[ℝ] Field ν where
  toFun w := I • w
  map_add' := smul_add _
  map_smul' := fun a w => smul_comm I a w
  norm_map' w := by change ‖I • w‖ = ‖w‖; rw [norm_smul, norm_I, one_mul]

theorem rotate_twice (w : Field ν) : rotate ν (rotate ν w) = -w := by
  change I • I • w = -w
  rw [smul_smul, I_mul_I, neg_one_smul]

def Test (n : ℕ) (f : ℂ → ℝ) : Prop :=
  ContDiff ℝ n f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ω

def dir (f : ℂ → ℝ) (e : ℂ) (z : ℂ) : ℝ := fderiv ℝ f z e

theorem test_dir {f : ℂ → ℝ} (hf : Test Ω 2 f) (e : ℂ) :
    Test Ω 1 (dir f e) := by
  have hsubset : tsupport (dir f e) ⊆ tsupport (fderiv ℝ f) := by
    apply closure_mono
    intro z hz
    change fderiv ℝ f z e ≠ 0 at hz
    change fderiv ℝ f z ≠ 0
    exact fun h => hz (by rw [h]; rfl)
  refine ⟨?_, ?_, hsubset.trans ((tsupport_fderiv_subset ℝ).trans hf.2.2)⟩
  · have h : ContDiff ℝ 1 (fderiv ℝ f) := hf.1.fderiv_right (by norm_num)
    exact h.clm_apply contDiff_const
  · exact (hf.2.1.fderiv ℝ).of_isClosed_subset (isClosed_tsupport _) hsubset

theorem test_neg {f : ℂ → ℝ} (hf : Test Ω 1 f) :
    Test Ω 1 (fun z => -f z) := by
  have hsubset : tsupport (fun z => -f z) ⊆ tsupport f := by
    apply closure_mono
    intro z hz
    exact neg_ne_zero.mp hz
  exact ⟨hf.1.neg, hf.2.1.of_isClosed_subset (isClosed_tsupport _) hsubset,
    hsubset.trans hf.2.2⟩

theorem mixed {f : ℂ → ℝ} (hf : Test Ω 2 f) (a b z : ℂ) :
    dir (dir f a) b z = dir (dir f b) a z := by
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.1.fderiv_right (by norm_num)
  have h : DifferentiableAt ℝ (fderiv ℝ f) z := hd.differentiable (by simp) z
  have hs : IsSymmSndFDerivAt ℝ f z :=
    hf.1.contDiffAt.isSymmSndFDerivAt (by simp [minSmoothness])
  unfold dir
  rw [fderiv_clm_apply h (differentiableAt_const a),
      fderiv_clm_apply h (differentiableAt_const b)]
  simpa using hs b a

def scalarTests : Set (Pair ν) :=
  {p | ∃ f : ℂ → ℝ, Test Ω 2 f ∧
    (∀ᵐ z ∂ν, p.1 z = f z) ∧
    (∀ᵐ z ∂ν, p.2 z = (dir f 1 z : ℂ) + I * (dir f I z : ℂ))}

def zeroGraph : Submodule ℝ (Pair ν) :=
  (Submodule.span ℝ (scalarTests Ω ν)).topologicalClosure

def vectorTests : Set (Pair ν) :=
  {p | ∃ a b : ℂ → ℝ, Test Ω 1 a ∧ Test Ω 1 b ∧
    (∀ᵐ z ∂ν, p.1 z = dir a 1 z + dir b I z) ∧
    (∀ᵐ z ∂ν, p.2 z = (a z : ℂ) + I * (b z : ℂ))}

def fullGraph : Submodule ℝ (Pair ν) where
  carrier := {q | ∀ p ∈ vectorTests Ω ν, ⟪p.1,q.1⟫_ℝ + ⟪p.2,q.2⟫_ℝ = 0}
  zero_mem' := by intro p _; simp
  add_mem' := by
    intro q r hq hr p hp
    change ⟪p.1,q.1+r.1⟫_ℝ + ⟪p.2,q.2+r.2⟫_ℝ = 0
    rw [inner_add_right,inner_add_right]
    linarith only [hq p hp, hr p hp]
  smul_mem' := by
    intro a q hq p hp
    change ⟪p.1,a • q.1⟫_ℝ + ⟪p.2,a • q.2⟫_ℝ = 0
    rw [real_inner_smul_right,real_inner_smul_right,← mul_add,hq p hp,mul_zero]


/-- The divergence of a rotated test gradient vanishes, by symmetry
of the two real Fréchet derivatives. -/
theorem stream_test {p : Pair ν} (hp : p ∈ scalarTests Ω ν) :
    (0, rotate ν p.2) ∈ vectorTests Ω ν := by
  obtain ⟨f,hf,_,hg⟩ := hp
  refine ⟨fun z => -dir f I z, dir f 1, test_neg Ω (test_dir Ω hf I),
    test_dir Ω hf 1, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_zero ℝ 2 ν] with z hz
    have hy : dir (fun z => -dir f I z) 1 z = -dir (dir f I) 1 z := by
      unfold dir
      rw [fderiv_neg]; rfl
    change (0 : Scalar ν) z = dir (fun z => -dir f I z) 1 z + dir (dir f 1) I z
    change (0 : Scalar ν) z = 0 at hz
    rw [hz,hy,mixed Ω hf I 1 z,neg_add_cancel]
  · filter_upwards [Lp.coeFn_smul I p.2,hg] with z hz hgz
    change (I • p.2 : Field ν) z = I * p.2 z at hz
    change (I • p.2 : Field ν) z = ((-dir f I z : ℝ) : ℂ) + I * (dir f 1 z : ℂ)
    rw [hz,hgz,mul_add,← mul_assoc,I_mul_I,Complex.ofReal_neg]
    ring

/-- Orthogonality passes from the compact tests to the entire
zero-boundary graph. -/
theorem perpendicular (p : Pair ν) (hp : p ∈ zeroGraph Ω ν)
    (q : Pair ν) (hq : q ∈ fullGraph Ω ν) : ⟪p.2,rotate ν q.2⟫_ℝ = 0 := by
  let A : Set (Pair ν) := {r | ⟪r.2,rotate ν q.2⟫_ℝ = 0}
  have hA : IsClosed A :=
    isClosed_eq (continuous_snd.inner continuous_const) continuous_const
  have hs : (Submodule.span ℝ (scalarTests Ω ν) : Set (Pair ν)) ⊆ A := by
    intro r hr
    change ⟪r.2,rotate ν q.2⟫_ℝ = 0
    induction hr using Submodule.span_induction with
    | mem a ha =>
      have h : ⟪(0 : Scalar ν),q.1⟫_ℝ + ⟪rotate ν a.2,q.2⟫_ℝ = 0 :=
        hq _ (stream_test Ω ν ha)
      rw [inner_zero_left,zero_add] at h
      rw [← (rotate ν).inner_map_map a.2 (rotate ν q.2), rotate_twice,
        inner_neg_right, h, neg_zero]
    | zero => simp
    | add a b _ _ h₁ h₂ => simp only [Prod.snd_add,inner_add_left,h₁,h₂,add_zero]
    | smul c a _ h =>
      change ⟪c • a.2,rotate ν q.2⟫_ℝ = 0
      rw [real_inner_smul_left,h,mul_zero]
  apply closure_minimal hs hA
  rw [← Submodule.topologicalClosure_coe]
  exact hp

/-- The weak curl condition, written as a single Lebesgue integral. -/
theorem weak_curl_integral {w : Field ν} {c : Scalar ν}
    (hc : WeakCurl (fullGraph Ω ν) (rotate ν) w c)
    (p : Pair ν) (hp : p ∈ fullGraph Ω ν) :
    (∫ z, (⟪c z,p.1 z⟫_ℝ + ⟪w z,(rotate ν p.2) z⟫_ℝ) ∂ν) = 0 := by
  rw [integral_add (L2.integrable_inner (𝕜:=ℝ) c p.1)
    (L2.integrable_inner (𝕜:=ℝ) w (rotate ν p.2)), ← L2.inner_def, ← L2.inner_def]
  exact hc p hp

/-- From a weak planar Neumann mode to a divergence-free admissible
L² field with the exact field energy. -/
theorem eigenfield {u : Scalar ν} {g : Field ν} {μ : ℝ}
    (hu : Neumann (fullGraph Ω ν) μ u g) :
    WeakDiv (zeroGraph Ω ν) (rotate ν g) 0 ∧
    WeakCurl (fullGraph Ω ν) (rotate ν) (rotate ν g) ((-μ) • u) ∧
    ‖(-μ) • u‖^2 = μ * ‖rotate ν g‖^2 :=
  rotated (perpendicular Ω ν) hu

/-- Field inequality on the plane. Exactness and the two Poincaré
bounds are separate analytic inputs. -/
theorem planar_energy {W : Field ν} {d c : Scalar ν} {μ : ℝ}
    (hμ : 0 < μ) (hpot : HasPotential (zeroGraph Ω ν) (fullGraph Ω ν) (rotate ν))
    (hD : ∀ p ∈ zeroGraph Ω ν, μ * ‖p.1‖^2 ≤ ‖p.2‖^2)
    (hH : ∀ q ∈ fullGraph Ω ν, ∃ v ∈ fullGraph Ω ν,
      v.2 = q.2 ∧ μ * ‖v.1‖^2 ≤ ‖v.2‖^2)
    (hd : WeakDiv (zeroGraph Ω ν) W d)
    (hc : WeakCurl (fullGraph Ω ν) (rotate ν) W c) :
    μ * ‖W‖^2 ≤ ‖d‖^2 + ‖c‖^2 :=
  weak_energy hμ hpot (perpendicular Ω ν) hD hH hd hc

end
end Plane
end HotSpots.Flux

namespace HotSpots.Flux
open scoped RealInnerProductSpace InnerProductSpace

variable {S Y : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- e represents the nonzero constant function. -/
def MeanZeroBound (H : Submodule ℝ (S × Y)) (e : S) (μ : ℝ) : Prop :=
  ∀ q ∈ H, ⟪q.1,e⟫_ℝ = 0 → μ * ‖q.1‖^2 ≤ ‖q.2‖^2

theorem center {H : Submodule ℝ (S × Y)} {e : S}
    (he : e ≠ 0) (hconst : (e,0) ∈ H)
    (q : S × Y) (hq : q ∈ H) :
    ∃ t : ℝ, (q.1 - t • e,q.2) ∈ H ∧ ⟪q.1 - t • e,e⟫_ℝ = 0 := by
  have hn : ⟪e,e⟫_ℝ ≠ 0 := fun h => he (inner_self_eq_zero.mp h)
  let t := ⟪q.1,e⟫_ℝ / ⟪e,e⟫_ℝ
  refine ⟨t, ?_, ?_⟩
  · have h := H.sub_mem hq (H.smul_mem t hconst)
    change (q.1 - t • e,q.2 - t • (0 : Y)) ∈ H at h
    simpa using h
  · rw [inner_sub_left,real_inner_smul_left,div_mul_cancel₀ _ hn,sub_self]

theorem representatives {H : Submodule ℝ (S × Y)} {e : S} {μ : ℝ}
    (he : e ≠ 0) (hconst : (e,0) ∈ H) (hgap : MeanZeroBound H e μ) :
    ∀ q ∈ H, ∃ v ∈ H, v.2 = q.2 ∧ μ * ‖v.1‖^2 ≤ ‖v.2‖^2 := by
  intro q hq
  obtain ⟨t,ht,hz⟩ := center he hconst q hq
  exact ⟨_,ht,rfl,hgap _ ht hz⟩

/-- Euler equation for an attained constrained Rayleigh bound. The
linear coefficient vanishes because scaling the minimizer itself removes
the quadratic term, yielding an affine function nonnegative on ℝ. -/
theorem variational {H : Submodule ℝ (S × Y)} {e u : S} {g : Y} {μ : ℝ}
    (he : e ≠ 0) (hconst : (e,0) ∈ H) (hgap : MeanZeroBound H e μ)
    (hu : (u,g) ∈ H) (hmean : ⟪u,e⟫_ℝ = 0) (heq : μ*‖u‖^2 = ‖g‖^2) :
    Neumann H μ u g := by
  refine ⟨hu, ?_⟩
  intro p hp
  obtain ⟨c,hc,hz⟩ := center he hconst p hp
  let q := p.1 - c • e
  have hq : ⟪u,q⟫_ℝ = ⟪u,p.1⟫_ℝ := by
    unfold q
    rw [inner_sub_right,real_inner_smul_right,hmean,mul_zero,sub_zero]
  let δ := ⟪g,p.2⟫_ℝ - μ*⟪u,p.1⟫_ℝ
  have hlin : ∀ t : ℝ, 0 ≤ 2*t*δ + (‖p.2‖^2 - μ*‖q‖^2) := by
    intro t
    have hm : (t • u + q,t • g + p.2) ∈ H := H.add_mem (H.smul_mem t hu) hc
    have hzero : ⟪t • u + q,e⟫_ℝ = 0 := by
      rw [inner_add_left,real_inner_smul_left,hmean,mul_zero,zero_add]; exact hz
    have h : μ * ‖t • u + q‖^2 ≤ ‖t • g + p.2‖^2 := hgap _ hm hzero
    rw [norm_add_sq_real,norm_add_sq_real,real_inner_smul_left,
      real_inner_smul_left,norm_smul,norm_smul,Real.norm_eq_abs,
      mul_pow,mul_pow,sq_abs,hq,← heq] at h
    unfold δ
    linarith only [h]
  by_contra hbad
  have hd : δ ≠ 0 := sub_ne_zero.mpr hbad
  let b := ‖p.2‖^2 - μ*‖q‖^2
  have ht := hlin ((-1-b)/δ)
  rw [mul_assoc,div_mul_cancel₀ _ hd] at ht
  have hb : 0 ≤ b := by simpa [b] using hlin 0
  change 0 ≤ 2 * (-1-b) + b at ht
  linarith only [ht,hb]

end HotSpots.Flux

namespace HotSpots.Flux.Plane
open MeasureTheory
open scoped RealInnerProductSpace InnerProductSpace
variable {Ω : Set ℂ} {ν : Measure ℂ}

theorem l2_energy {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (f : Lp X 2 ν) : (∫ z, ‖f z‖^2 ∂ν) = ‖f‖^2 := by
  have h : ⟪f,f⟫_ℝ = ∫ z, ⟪f z,f z⟫_ℝ ∂ν := L2.inner_def f f
  simp only [real_inner_self_eq_norm_sq] at h
  exact h.symm

theorem from_attainment {μ : ℝ} {u e : Scalar ν} {g : Field ν}
    (he : e ≠ 0) (hconst : (e,0) ∈ fullGraph Ω ν)
    (hgap : MeanZeroBound (fullGraph Ω ν) e μ)
    (hu : (u,g) ∈ fullGraph Ω ν) (hmean : ⟪u,e⟫_ℝ = 0)
    (heq : μ * (∫ z, ‖u z‖^2 ∂ν) = ∫ z, ‖g z‖^2 ∂ν) :
    WeakDiv (zeroGraph Ω ν) (rotate ν g) 0 ∧
    WeakCurl (fullGraph Ω ν) (rotate ν) (rotate ν g) ((-μ) • u) ∧
    ‖(-μ) • u‖^2 = μ * ‖rotate ν g‖^2 := by
  rw [l2_energy,l2_energy] at heq
  exact eigenfield Ω ν (variational he hconst hgap hu hmean heq)

theorem energy_integrals {μ : ℝ} {W : Field ν} {e d c : Scalar ν}
    (hμ : 0 < μ) (he : e ≠ 0) (hconst : (e,0) ∈ fullGraph Ω ν)
    (hgap : MeanZeroBound (fullGraph Ω ν) e μ)
    (hD : ∀ p ∈ zeroGraph Ω ν, μ * ‖p.1‖^2 ≤ ‖p.2‖^2)
    (hpot : HasPotential (zeroGraph Ω ν) (fullGraph Ω ν) (rotate ν))
    (hd : WeakDiv (zeroGraph Ω ν) W d) (hc : WeakCurl (fullGraph Ω ν) (rotate ν) W c) :
    μ * (∫ z, ‖W z‖^2 ∂ν) ≤ (∫ z, ‖d z‖^2 ∂ν) + (∫ z, ‖c z‖^2 ∂ν) := by
  rw [l2_energy,l2_energy,l2_energy]
  exact planar_energy Ω ν hμ hpot hD (representatives he hconst hgap) hd hc

end HotSpots.Flux.Plane


/-!
## Bounded data for a weak adjoint equation

The test space is purely algebraic. No completeness, range closedness,
or boundedness of the test operator is required. The Hilbert space may
be real or complex. The second slot of the inner product is linear.
-/

namespace HotSpots.Adjoint

open scoped InnerProductSpace

variable {𝕜 V H : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Riesz representation on the image of an operator, with an explicit
squared norm bound. We project off the closure of the image of the kernel
of the data. This also works for non-injective test operators. -/
theorem represent_on_tests (T : V →ₗ[𝕜] H) (b : V →ₗ[𝕜] 𝕜) {C : ℝ}
    (hc : 0 ≤ C) (h : ∀ v, ‖b v‖ ^ 2 ≤ C * ‖T v‖ ^ 2) :
    ∃ A : H, ‖A‖ ^ 2 ≤ C ∧ ∀ v : V, ⟪A, T v⟫_𝕜 = b v := by
  by_cases hz : ∀ v, b v = 0
  · exact ⟨0, by simpa using hc, fun v => by rw [hz, inner_zero_left]⟩
  push_neg at hz
  obtain ⟨v, hv⟩ := hz
  let u := (b v)⁻¹ • v
  have hu : b u = 1 := by simp [u, hv]
  let K := Submodule.map T (LinearMap.ker b)
  let M := K.topologicalClosure
  haveI : CompleteSpace M := K.isClosed_topologicalClosure.completeSpace_coe
  let p : M := M.orthogonalProjection (T u)
  let z := T u - (p : H)
  have hcset : (M : Set H) ⊆ {x : H | 1 ≤ C * ‖T u - x‖ ^ 2} := by
    rw [show (M : Set H) = closure (K : Set H) from K.topologicalClosure_coe]
    apply closure_minimal
    · rintro _ ⟨x, hx, rfl⟩
      have hbx : b x = 0 := LinearMap.mem_ker.mp hx
      change 1 ≤ C * ‖T u - T x‖ ^ 2
      simpa [map_sub, hu, hbx] using h (u - x)
    · exact isClosed_le continuous_const
        (continuous_const.mul (((continuous_const.sub continuous_id).norm).pow 2))
  have hzbound : 1 ≤ C * ‖z‖ ^ 2 := hcset p.property
  have hzpos : 0 < ‖z‖ := by
    by_contra! ht
    have he := le_antisymm ht (norm_nonneg z)
    simp [he] at hzbound
    exact not_le.mpr zero_lt_one hzbound
  have horth : ∀ y ∈ M, ⟪z, y⟫_𝕜 = 0 :=
    (M.mem_orthogonal' _).mp (Submodule.sub_orthogonalProjection_mem_orthogonal (T u))
  have huinner : ⟪z, T u⟫_𝕜 = (‖z‖ : 𝕜) ^ 2 := by
    calc
      _ = ⟪z, z⟫_𝕜 := by
        have he : ⟪z, z⟫_𝕜 = ⟪z, T u - (p : H)⟫_𝕜 := rfl
        rw [he, inner_sub_right, horth _ p.property, sub_zero]
      _ = _ := inner_self_eq_norm_sq_to_K z
  refine ⟨((‖z‖ : 𝕜) ^ 2)⁻¹ • z, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_pow, RCLike.norm_ofReal, abs_of_pos hzpos,
        inv_mul_eq_div]
    rw [show ‖z‖ / ‖z‖ ^ 2 = 1 / ‖z‖ by
          apply (div_eq_div_iff (pow_ne_zero 2 hzpos.ne') hzpos.ne').mpr
          ring, div_pow, one_pow]
    exact (div_le_iff₀ (pow_pos hzpos 2)).mpr hzbound
  · intro x
    have hker : x - b x • u ∈ LinearMap.ker b := by
      simp [LinearMap.mem_ker, hu]
    have hm : T (x - b x • u) ∈ M :=
      K.le_topologicalClosure (Submodule.mem_map.mpr ⟨_, hker, rfl⟩)
    have hi := horth _ hm
    rw [map_sub, map_smul, inner_sub_right, inner_smul_right, huinner] at hi
    rw [inner_smul_left, map_inv₀, map_pow, RCLike.conj_ofReal, sub_eq_zero.mp hi,
      mul_left_comm, inv_mul_cancel₀ (pow_ne_zero 2 (RCLike.ofReal_ne_zero.mpr hzpos.ne')),
      mul_one]


/-- The estimate for the weak solution with the full factor 1/2.
For the disk application R is multiplication by 1/d, T is the formal
adjoint of ∂, and f = -d m U in the weighted Hilbert space. -/
theorem weak_solution (T R : V →ₗ[𝕜] H)
    (h : ∀ v, 2 * ‖R v‖^2 ≤ ‖T v‖^2) (f : H) :
    ∃ A : H, ‖A‖^2 ≤ ‖f‖^2 / 2 ∧
      ∀ v : V, ⟪A, T v⟫_𝕜 = ⟪f, R v⟫_𝕜 := by
  let b : V →ₗ[𝕜] 𝕜 :=
    { toFun := fun v => ⟪f, R v⟫_𝕜
      map_add' := by intros; rw [map_add, inner_add_right]
      map_smul' := by intros; rw [map_smul, inner_smul_right]; rfl }
  apply represent_on_tests T b (div_nonneg (sq_nonneg _) (by norm_num))
  intro v
  have he := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm f (R v) (𝕜 := 𝕜)) 2
  change ‖⟪f, R v⟫_𝕜‖^2 ≤ _
  nlinarith only [he, mul_le_mul_of_nonneg_left (h v) (sq_nonneg ‖f‖)]

omit [CompleteSpace H] in
/-- The commutator identity [D,T] = 2R² on test functions gives
the precise squared norm identity by adjointness. Here I embeds tests
in the weighted space. Neither derivative must be a bounded operator. -/
theorem adjoint_norm (I : V →ₗ[𝕜] H) (D T R : V →ₗ[𝕜] V)
    (hadj : ∀ u v, ⟪I (D u), I v⟫_𝕜 = ⟪I u, I (T v)⟫_𝕜)
    (hsym : ∀ u v, ⟪I (R u), I v⟫_𝕜 = ⟪I u, I (R v)⟫_𝕜)
    (hcomm : ∀ v, D (T v) = T (D v) + R (R v) + R (R v)) (v : V) :
    ‖I (T v)‖ ^ 2 = ‖I (D v)‖ ^ 2 + 2 * ‖I (R v)‖ ^ 2 := by
  have hrev : ⟪I (T (D v)), I v⟫_𝕜 = ⟪I (D v), I (D v)⟫_𝕜 := by
    rw [hadj v (D v)]
    rw [← inner_conj_symm, ← hadj v (D v), inner_self_eq_norm_sq_to_K, map_pow,
      RCLike.conj_ofReal]
  have he := (hadj (T v) v).symm
  rw [hcomm, map_add, map_add, inner_add_left, inner_add_left, hrev, hsym (R v) v,
    inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at he
  apply RCLike.ofReal_injective (K := 𝕜)
  rw [RCLike.ofReal_pow, RCLike.ofReal_add, RCLike.ofReal_pow,
    RCLike.ofReal_mul, RCLike.ofReal_pow, RCLike.ofReal_ofNat, he]
  ring

/-- Weak solvability from the formal adjoint, the multiplier
symmetry and the commutator equation on tests. -/
theorem solve_commutator (I : V →ₗ[𝕜] H) (D T R : V →ₗ[𝕜] V)
    (hadj : ∀ u v, ⟪I (D u), I v⟫_𝕜 = ⟪I u, I (T v)⟫_𝕜)
    (hsym : ∀ u v, ⟪I (R u), I v⟫_𝕜 = ⟪I u, I (R v)⟫_𝕜)
    (hcomm : ∀ v, D (T v) = T (D v) + R (R v) + R (R v)) (f : H) :
    ∃ A : H, ‖A‖^2 ≤ ‖f‖^2 / 2 ∧
      ∀ v : V, ⟪A, I (T v)⟫_𝕜 = ⟪f, I (R v)⟫_𝕜 := by
  apply weak_solution (I.comp T) (I.comp R) _ f
  intro v
  simp only [LinearMap.comp_apply, adjoint_norm I D T R hadj hsym hcomm]
  exact le_add_of_nonneg_left (sq_nonneg _)

end HotSpots.Adjoint


/-!
## Pointwise computation for the disk weight

The Wirtinger derivatives below are defined from real Fréchet derivatives.
The two signs in W give ∂ and ∂̄. All claims are local, so the values of
the rational functions at the puncture or on the unit circle do not enter.
-/
namespace HotSpots.Wirtinger

open Complex
open scoped ComplexConjugate
noncomputable section

def W (a : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * (fderiv ℝ f z 1 + a * fderiv ℝ f z I)

def D := W (-I)
def Db := W I
def d (z : ℂ) := 1 - z * conj z
def R (f : ℂ → ℂ) (z : ℂ) := (d z)⁻¹ * f z
def coeff (z : ℂ) := 2 * z * (d z)⁻¹ + (conj z)⁻¹
def T (f : ℂ → ℂ) (z : ℂ) := coeff z * f z - Db f z

variable {f g : ℂ → ℂ} {z : ℂ}

theorem w_add (a : ℂ) (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    W a (fun y => f y + g y) z = W a f z + W a g z := by
  unfold W
  rw [fderiv_add hf hg]
  simp only [ContinuousLinearMap.add_apply]
  ring

theorem w_sub (a : ℂ) (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    W a (fun y => f y - g y) z = W a f z - W a g z := by
  unfold W
  rw [fderiv_sub hf hg]
  simp only [ContinuousLinearMap.sub_apply]
  ring

theorem w_mul (a : ℂ) (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    W a (fun y => f y * g y) z = W a f z * g z + f z * W a g z := by
  unfold W
  rw [fderiv_mul hf hg]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

theorem w_const (a c z : ℂ) : W a (fun _ => c) z = 0 := by
  unfold W
  rw [(hasFDerivAt_const c z).fderiv]
  simp

theorem w_inv (a : ℂ) (hf : DifferentiableAt ℝ f z) (hne : f z ≠ 0) :
    W a (fun y => (f y)⁻¹) z = -(f z)⁻¹ ^ 2 * W a f z := by
  have he : (fun y => f y * (f y)⁻¹) =ᶠ[nhds z] (fun _ => (1 : ℂ)) :=
    (hf.continuousAt.eventually_ne hne).mono fun _ h => mul_inv_cancel₀ h
  have he' : W a (fun y => f y * (f y)⁻¹) z = 0 := by
    unfold W
    rw [he.fderiv_eq, (hasFDerivAt_const (1 : ℂ) z).fderiv]
    simp
  rw [w_mul a hf (hf.inv hne), add_eq_zero_iff_eq_neg] at he'
  apply mul_left_cancel₀ hne
  rw [← neg_neg (f z * W a (fun y => (f y)⁻¹) z), ← he']
  field_simp
  ring

private theorem diff_identity (z : ℂ) :
    DifferentiableAt ℝ (fun y : ℂ => y) z := differentiableAt_id

private theorem diff_conj (z : ℂ) :
    DifferentiableAt ℝ (fun y : ℂ => conj y) z :=
  conjCLE.hasFDerivAt.differentiableAt

theorem d_differentiable (z : ℂ) : DifferentiableAt ℝ d z :=
  (differentiableAt_const _).sub ((diff_identity z).mul (diff_conj z))

theorem d_eq (z : ℂ) : d z = ((1 - normSq z : ℝ) : ℂ) := by
  simp [d, mul_conj]

theorem d_ne (hz : normSq z < 1) : d z ≠ 0 := by
  rw [d_eq, ofReal_ne_zero]
  exact sub_ne_zero.mpr hz.ne'

theorem coeff_diff (hz : z ≠ 0) (hd : d z ≠ 0) : DifferentiableAt ℝ coeff z :=
  (((differentiableAt_const (2 : ℂ)).mul differentiableAt_id).mul
      ((d_differentiable z).inv hd)).add ((diff_conj z).inv ((map_ne_zero _).mpr hz))

theorem D_id (z : ℂ) : W (-I) (fun y => y) z = 1 := by
  unfold W
  rw [show fderiv ℝ (fun y : ℂ => y) z = ContinuousLinearMap.id ℝ ℂ
    from (hasFDerivAt_id (𝕜 := ℝ) z).fderiv]
  simp [neg_mul, I_mul_I]
  norm_num

theorem D_conj (z : ℂ) : W (-I) (fun y => conj y) z = 0 := by
  unfold W
  rw [show fderiv ℝ (fun y : ℂ => conj y) z = conjCLE.toContinuousLinearMap
    from conjCLE.hasFDerivAt.fderiv]
  simp [I_mul_I]

theorem D_d (z : ℂ) : W (-I) d z = -conj z := by
  unfold d
  rw [w_sub _ (differentiableAt_const _) ((diff_identity z).mul (diff_conj z)),
    w_const, w_mul _ (diff_identity z) (diff_conj z), D_id, D_conj]
  ring

theorem D_coeff (hz : z ≠ 0) (hd : d z ≠ 0) :
    W (-I) coeff z = 2 * (d z)⁻¹ ^ 2 := by
  have h1 : DifferentiableAt ℝ (fun y : ℂ => 2 * y) z :=
    (differentiableAt_const (2 : ℂ)).mul differentiableAt_id
  have h2 := (d_differentiable z).inv hd
  have hc : conj z ≠ 0 := (map_ne_zero _).mpr hz
  unfold coeff
  rw [w_add _ (h1.mul h2) ((diff_conj z).inv hc), w_mul _ h1 h2,
    w_mul _ (differentiableAt_const _) (diff_identity z), w_const, D_id,
    w_inv _ (d_differentiable z) hd, D_d, w_inv _ (diff_conj z) hc, D_conj]
  unfold d at *
  field_simp
  ring

theorem w_diff (a : ℂ) (hf : ContDiffAt ℝ 2 f z) :
    DifferentiableAt ℝ (W a f) z := by
  have h := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  exact (differentiableAt_const _).mul ((h.clm_apply (differentiableAt_const _)).add
    ((differentiableAt_const _).mul (h.clm_apply (differentiableAt_const _))))

theorem w_deriv (a v : ℂ) (hf : ContDiffAt ℝ 2 f z) :
    fderiv ℝ (W a f) z v =
      (2 : ℂ)⁻¹ * (fderiv ℝ (fderiv ℝ f) z v 1 +
                    a * fderiv ℝ (fderiv ℝ f) z v I) := by
  have h := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have hx := h.clm_apply (differentiableAt_const 1)
  have hy := h.clm_apply (differentiableAt_const I)
  have ht := (differentiableAt_const a).mul hy
  unfold W
  rw [fderiv_const_mul (hx.add ht), fderiv_add hx ht, fderiv_const_mul hy,
    fderiv_clm_apply h (differentiableAt_const 1), fderiv_clm_apply h (differentiableAt_const I)]
  simp [mul_add]

theorem w_commute (a b : ℂ) (hf : ContDiffAt ℝ 2 f z) :
    W a (W b f) z = W b (W a f) z := by
  have h := (hf.isSymmSndFDerivAt (by simp)).eq (1 : ℂ) I
  have defw (c e : ℂ) : W c (W e f) z = (2 : ℂ)⁻¹ *
      (fderiv ℝ (W e f) z 1 + c * fderiv ℝ (W e f) z I) := rfl
  rw [defw a b, defw b a]
  simp only [w_deriv _ _ hf, h]
  ring

/-- On every C² function at an interior point of the punctured disk,
[∂, T] is twice multiplication by the inverse square of d. -/
theorem pointwise_commutator (hf : ContDiffAt ℝ 2 f z) (hz : z ≠ 0) (hu : normSq z < 1) :
    D (T f) z = T (D f) z + R (R f) z + R (R f) z := by
  have hd := d_ne hu
  have hf' := hf.differentiableAt (by norm_num)
  have hc := coeff_diff hz hd
  unfold T D Db R
  rw [w_sub _ (hc.mul hf') (w_diff _ hf), w_mul _ hc hf', D_coeff hz hd, w_commute _ _ hf]
  ring


/-- The complex-valued expression for the real weight on the disk. -/
def weight (z : ℂ) := d z * d z * (z * conj z)⁻¹

theorem weight_real (z : ℂ) : weight z = (((1 - normSq z)^2 / normSq z : ℝ) : ℂ) := by
  unfold weight
  rw [d_eq, mul_conj, ofReal_div, ofReal_pow, div_eq_mul_inv, pow_two]

theorem Db_id (z : ℂ) : W I (fun y => y) z = 0 := by
  unfold W
  rw [show fderiv ℝ (fun y : ℂ => y) z = ContinuousLinearMap.id ℝ ℂ
    from (hasFDerivAt_id (𝕜 := ℝ) z).fderiv]
  simp [I_mul_I]

theorem Db_conj (z : ℂ) : W I (fun y => conj y) z = 1 := by
  unfold W
  rw [show fderiv ℝ (fun y : ℂ => conj y) z = conjCLE.toContinuousLinearMap
    from conjCLE.hasFDerivAt.fderiv]
  simp [I_mul_I]
  norm_num

theorem Db_d (z : ℂ) : W I d z = -z := by
  unfold d
  rw [w_sub _ (differentiableAt_const _) ((diff_identity z).mul (diff_conj z)),
    w_const, w_mul _ (diff_identity z) (diff_conj z), Db_id, Db_conj]
  ring

theorem weight_diff (hz : z ≠ 0) : DifferentiableAt ℝ weight z :=
  ((d_differentiable z).mul (d_differentiable z)).mul
    (((diff_identity z).mul (diff_conj z)).inv (mul_ne_zero hz ((map_ne_zero _).mpr hz)))

theorem Db_weight (hz : z ≠ 0) (hd : d z ≠ 0) :
    W I weight z = -(weight z * coeff z) := by
  have hc : conj z ≠ 0 := (map_ne_zero _).mpr hz
  have hr := (diff_identity z).mul (diff_conj z)
  have hr' : z * conj z ≠ 0 := mul_ne_zero hz hc
  have h := d_differentiable z
  unfold weight coeff
  rw [w_mul _ (h.mul h) (hr.inv hr'), w_mul _ h h, Db_d,
    w_inv _ hr hr', w_mul _ (diff_identity z) (diff_conj z), Db_id, Db_conj]
  field_simp
  ring

/-- This is the pointwise adjoint formula for use before integration
against test functions with compact support in the punctured disk. -/
theorem weighted_adjoint (hf : DifferentiableAt ℝ f z) (hz : z ≠ 0) (hu : normSq z < 1) :
    weight z * T f z = -Db (fun y => weight y * f y) z := by
  unfold T Db
  rw [w_mul _ (weight_diff hz) hf, Db_weight hz (d_ne hu)]
  ring

end
end HotSpots.Wirtinger


/-!
## The disk weak equation in weighted L²

I is the linear inclusion of smooth tests in weighted L² and F gives
their smooth representatives. The concrete integration by parts on
tests enters as the hypothesis hadj. The commutator and symmetry of
multiplication by 1/d are proved here, not assumed.
-/
namespace HotSpots.DiskWeak

open MeasureTheory Complex
open scoped InnerProductSpace ComplexConjugate
open HotSpots.Wirtinger
noncomputable section

def disk : Set ℂ := {z | z ≠ 0 ∧ normSq z < 1}
def μ : Measure ℂ := ((volume : Measure ℂ).withDensity
    (fun z => ENNReal.ofReal ((1 - normSq z)^2 / normSq z))).restrict disk
abbrev H := Lp ℂ 2 μ

theorem in_disk : ∀ᵐ z ∂μ, z ∈ disk := by
  apply ae_restrict_mem
  exact (measurableSet_singleton (0 : ℂ)).compl.inter
    (measurableSet_lt continuous_normSq.measurable measurable_const)

theorem R_symmetric (z : ℂ) (f g : ℂ → ℂ) :
    ⟪R f z, g z⟫_ℂ = ⟪f z, R g z⟫_ℂ := by
  rw [RCLike.inner_apply, RCLike.inner_apply]
  simp only [R, d_eq, map_mul, map_inv₀, Complex.conj_ofReal]
  ring

theorem norm_sq_integral (A : H) :
    ‖A‖^2 = ∫ z, ‖A z‖^2 ∂μ := by
  calc
    ‖A‖^2 = ⟪A, A⟫_ℝ := (real_inner_self_eq_norm_sq A).symm
    _ = _ := by
      rw [L2.inner_def]
      simp only [real_inner_self_eq_norm_sq]

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- For any space of tests on the punctured disk stable under D, T and
R, the weak equation has a solution as soon as integration by parts
identifies T with the formal adjoint. The datum is −dmU in weighted L². -/
theorem solve (F : V →ₗ[ℂ] ℂ → ℂ) (j : V →ₗ[ℂ] H)
    (L B P : V →ₗ[ℂ] V)
    (hf : ∀ v z, z ∈ disk → ContDiffAt ℝ 2 (F v) z)
    (hi : ∀ v, ∀ᵐ z ∂μ, j v z = F v z)
    (hext : ∀ u v, (∀ z ∈ disk, F u z = F v z) → u = v)
    (hL : ∀ v, F (L v) = D (F v))
    (hB : ∀ v, F (B v) = T (F v))
    (hP : ∀ v, F (P v) = R (F v))
    (hadj : ∀ u v, ⟪j (L u), j v⟫_ℂ = ⟪j u, j (B v)⟫_ℂ)
    (g : ℂ → ℂ) (f : H) (hdata : ∀ᵐ z ∂μ, f z = d z * g z) :
    ∃ A : H, (∫ z, ‖A z‖^2 ∂μ) ≤ (∫ z, ‖d z * g z‖^2 ∂μ) / 2 ∧
      ∀ v : V, (∫ z, ⟪A z, T (F v) z⟫_ℂ ∂μ) = ∫ z, ⟪g z, F v z⟫_ℂ ∂μ := by
  have hsym : ∀ u v, ⟪j (P u), j v⟫_ℂ = ⟪j u, j (P v)⟫_ℂ := by
    intro u v
    rw [L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hi (P u), hi v, hi u, hi (P v)] with z h1 h2 h3 h4
    rw [h1, h2, h3, h4, hP, hP]
    exact R_symmetric z (F u) (F v)
  have hcomm : ∀ v, L (B v) = B (L v) + P (P v) + P (P v) := by
    intro v
    apply hext
    intro z hz
    simp only [map_add, Pi.add_apply, hL, hB, hP]
    exact pointwise_commutator (hf v z hz) hz.1 hz.2
  obtain ⟨A, hA, ht⟩ := HotSpots.Adjoint.solve_commutator j L B P hadj hsym hcomm f
  have hnorm : ‖f‖^2 = ∫ z, ‖d z * g z‖^2 ∂μ := by
    rw [norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [hdata] with z he
    rw [he]
  rw [norm_sq_integral A, hnorm] at hA
  refine ⟨A, hA, ?_⟩
  intro v
  calc
    _ = ⟪A, j (B v)⟫_ℂ := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hi (B v)] with z he
        rw [he, hB]
    _ = ⟪f, j (P v)⟫_ℂ := ht v
    _ = _ := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hi (P v), hdata, in_disk] with z he hs hz
        rw [he, hs, hP, RCLike.inner_apply, RCLike.inner_apply]
        simp only [R, d_eq, map_mul, Complex.conj_ofReal]
        have hd := d_ne hz.2
        rw [d_eq, ofReal_sub, ofReal_one] at hd
        field_simp
        ring

end
end HotSpots.DiskWeak


/-!
## Weighted integration by parts in the punctured disk
-/
namespace HotSpots.DiskWeak

open MeasureTheory Complex
open scoped InnerProductSpace ComplexConjugate
open HotSpots.Wirtinger
noncomputable section

theorem integral_Db_zero {p : ℂ → ℂ} (h : ContDiff ℝ 1 p) (hc : HasCompactSupport p) :
    (∫ z, Db p z) = 0 := by
  have hi (v : ℂ) : Integrable (fun z => fderiv ℝ p z v) volume :=
    ((h.continuous_fderiv le_rfl).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ v)
  have he (v : ℂ) : (∫ z, fderiv ℝ p z v) = 0 := by
    have hh := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := volume) (f := fun _ : ℂ => (1 : ℂ)) (g := p) (v := v)
      (by simp) (by simpa using hi v)
      (by simpa using (h.continuous.integrable_of_hasCompactSupport hc : Integrable p volume))
      (differentiable_const _) (h.differentiable le_rfl)
    simpa using hh
  unfold Db W
  rw [integral_const_mul, integral_add (hi 1) ((hi I).const_mul I), integral_const_mul, he, he]
  ring

theorem Db_conj_fun {u : ℂ → ℂ} {z : ℂ} (hu : DifferentiableAt ℝ u z) :
    Db (fun x => conj (u x)) z = conj (D u z) := by
  have h : HasFDerivAt (fun x => conj (u x))
      (conjCLE.toContinuousLinearMap.comp (fderiv ℝ u z)) z :=
    conjCLE.hasFDerivAt.comp z hu.hasFDerivAt
  unfold Db D W
  rw [h.fderiv]
  simp [map_ofNat]

def flux (u v : ℂ → ℂ) (z : ℂ) := (weight z * v z) * conj (u z)

theorem flux_zero_near {u v : ℂ → ℂ} {z : ℂ} (hs : tsupport v ⊆ disk) (hz : z ∉ disk) :
    flux u v =ᶠ[nhds z] fun _ => 0 := by
  have hz' : z ∉ tsupport v := fun h => hz (hs h)
  have he := not_mem_tsupport_iff_eventuallyEq.mp hz'
  filter_upwards [he] with x hx
  simp [flux, hx]

theorem flux_smooth {u v : ℂ → ℂ}
    (hu : ∀ z ∈ disk, ContDiffAt ℝ 2 u z)
    (hv : ∀ z ∈ disk, ContDiffAt ℝ 2 v z)
    (hs : tsupport v ⊆ disk) : ContDiff ℝ 1 (flux u v) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ disk
  · have hi : ContDiffAt ℝ 1 (fun y : ℂ => y) z := contDiffAt_id
    have hc : ContDiffAt ℝ 1 (fun y : ℂ => conj y) z := conjCLE.contDiff.contDiffAt
    have hd : ContDiffAt ℝ 1 d z := contDiffAt_const.sub (hi.mul hc)
    have hw : ContDiffAt ℝ 1 weight z :=
      (hd.mul hd).mul ((hi.mul hc).inv (mul_ne_zero hz.1 ((map_ne_zero _).mpr hz.1)))
    have hco : ContDiffAt ℝ 1 (fun y => conj (u y)) z :=
      conjCLE.contDiff.contDiffAt.comp z ((hu z hz).of_le (by norm_num))
    exact (hw.mul ((hv z hz).of_le (by norm_num))).mul hco
  · exact contDiffAt_const.congr_of_eventuallyEq (flux_zero_near hs hz)

theorem Db_flux {u v : ℂ → ℂ} {z : ℂ} (hz : z ∈ disk)
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
    Db (flux u v) z = weight z * (⟪D u z,v z⟫_ℂ - ⟪u z,T v z⟫_ℂ) := by
  have hc : DifferentiableAt ℝ (fun y => conj (u y)) z :=
    conjCLE.hasFDerivAt.differentiableAt.comp z hu
  have he : Db (fun y => weight y * v y) z = -(weight z * T v z) := by
    rw [weighted_adjoint hv hz.1 hz.2, neg_neg]
  unfold flux Db
  unfold Db at he
  rw [w_mul _ ((weight_diff hz.1).mul hv) hc, he, RCLike.inner_apply, RCLike.inner_apply]
  rw [show W I (fun y => conj (u y)) z = conj (D u z) from Db_conj_fun hu]
  ring

theorem weighted_test_integral {u v : ℂ → ℂ}
    (hu : ∀ z ∈ disk, ContDiffAt ℝ 2 u z)
    (hv : ∀ z ∈ disk, ContDiffAt ℝ 2 v z)
    (hs : tsupport v ⊆ disk) (hc : HasCompactSupport v) :
    (∫ z, ⟪D u z,v z⟫_ℂ - ⟪u z,T v z⟫_ℂ ∂μ) = 0 := by
  have hf : HasCompactSupport (flux u v) :=
    (hc.mul_left (f := weight)).mul_right
  have hm : MeasurableSet disk := (measurableSet_singleton (0 : ℂ)).compl.inter
    (measurableSet_lt continuous_normSq.measurable measurable_const)
  have hn : Measurable (fun z => ENNReal.ofReal ((1 - normSq z)^2 / normSq z)) :=
    (((measurable_const.sub continuous_normSq.measurable).pow_const 2).div
      continuous_normSq.measurable).ennreal_ofReal
  unfold μ
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hn
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ hm, ← integral_indicator hm,
    ← integral_Db_zero (flux_smooth hu hv hs) hf]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun z => ?_
  by_cases hz : z ∈ disk
  · rw [Set.indicator_of_mem hz, Db_flux hz ((hu z hz).differentiableAt (by norm_num))
        ((hv z hz).differentiableAt (by norm_num)), weight_real, ENNReal.toReal_ofReal,
        Complex.real_smul]
    exact div_nonneg (sq_nonneg _) (normSq_nonneg _)
  · rw [Set.indicator_of_not_mem hz]
    unfold Db W
    rw [(flux_zero_near (u := u) hs hz).fderiv_eq]
    simp


variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Weak solvability for any test presentation closed under the
differential operators, with compact support in the punctured disk.
The adjoint integration identity is proved inside this theorem. -/
theorem solve_on_compact_tests (F : V →ₗ[ℂ] ℂ → ℂ) (j : V →ₗ[ℂ] H)
    (L B P : V →ₗ[ℂ] V)
    (hf : ∀ v z, z ∈ disk → ContDiffAt ℝ 2 (F v) z)
    (hs : ∀ v, tsupport (F v) ⊆ disk)
    (hc : ∀ v, HasCompactSupport (F v))
    (hi : ∀ v, ∀ᵐ z ∂μ, j v z = F v z)
    (hext : ∀ u v, (∀ z ∈ disk, F u z = F v z) → u = v)
    (hL : ∀ v, F (L v) = D (F v))
    (hB : ∀ v, F (B v) = T (F v))
    (hP : ∀ v, F (P v) = R (F v))
    (g : ℂ → ℂ) (f : H) (hdata : ∀ᵐ z ∂μ, f z = d z * g z) :
    ∃ A : H, (∫ z, ‖A z‖^2 ∂μ) ≤ (∫ z, ‖d z * g z‖^2 ∂μ) / 2 ∧
      ∀ v : V, (∫ z, ⟪A z, T (F v) z⟫_ℂ ∂μ) = ∫ z, ⟪g z, F v z⟫_ℂ ∂μ := by
  apply solve F j L B P hf hi hext hL hB hP _ g f hdata
  intro u v
  rw [L2.inner_def, L2.inner_def, ← sub_eq_zero,
    ← integral_sub (L2.integrable_inner (j (L u)) (j v)) (L2.integrable_inner (j u) (j (B v)))]
  refine Eq.trans (integral_congr_ae ?_) (weighted_test_integral (hf u) (hf v) (hs v) (hc v))
  filter_upwards [hi (L u), hi v, hi u, hi (B v)] with z h1 h2 h3 h4
  rw [h1, h2, h3, h4, hL, hB]

end
end HotSpots.DiskWeak


namespace HotSpots.DiskWeak

open MeasureTheory Complex
open scoped InnerProductSpace ComplexConjugate ContDiff
open HotSpots.Wirtinger
noncomputable section

/-- The actual space of all complex-valued smooth compactly supported
tests on the punctured disk. -/
def tests : Submodule ℂ (ℂ → ℂ) where
  carrier := {u | ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ disk}
  zero_mem' := by
    refine ⟨contDiff_const, HasCompactSupport.zero, ?_⟩
    simp [tsupport, Function.support]
  add_mem' := by
    intro f g hf hg
    exact ⟨hf.1.add hg.1, hf.2.1.add hg.2.1,
      tsupport_add.trans (Set.union_subset hf.2.2 hg.2.2)⟩
  smul_mem' := by
    intro a f hf
    exact ⟨contDiff_const.mul hf.1, hf.2.1.smul_left (f := fun _ => a),
      (tsupport_smul_subset_right (fun _ => a) f).trans hf.2.2⟩

theorem outside {u : ℂ → ℂ} (hu : u ∈ tests) {z : ℂ} (hz : z ∉ disk) :
    u =ᶠ[nhds z] fun _ => 0 :=
  not_mem_tsupport_iff_eventuallyEq.mp (fun h => hz (hu.2.2 h))

theorem in_L2 {u : ℂ → ℂ} (hu : u ∈ tests) : MemLp u 2 μ := by
  have hm : MeasurableSet disk := (measurableSet_singleton (0 : ℂ)).compl.inter
    (measurableSet_lt continuous_normSq.measurable measurable_const)
  have hn : Measurable (fun z => ENNReal.ofReal ((1 - normSq z)^2 / normSq z)) :=
    (((measurable_const.sub continuous_normSq.measurable).pow_const 2).div
      continuous_normSq.measurable).ennreal_ofReal
  rw [memLp_two_iff_integrable_sq_norm hu.1.continuous.aestronglyMeasurable]
  unfold μ
  rw [restrict_withDensity hm,
      integrable_withDensity_iff_integrable_smul' hn
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (div_nonneg (sq_nonneg _) (normSq_nonneg _)), smul_eq_mul]
  apply Integrable.restrict
  apply Continuous.integrable_of_hasCompactSupport
  · rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z ∈ disk
    · exact (((continuousAt_const.sub continuous_normSq.continuousAt).pow 2).div
        continuous_normSq.continuousAt (ne_of_gt (normSq_pos.mpr hz.1))).mul
          (hu.1.continuous.continuousAt.norm.pow 2)
    · apply (continuousAt_const (y := (0 : ℝ))).congr
      filter_upwards [outside hu hz] with y hy
      simp [hy]
  · refine HasCompactSupport.intro hu.2.1 ?_
    intro z hz
    have he : u z = 0 := (not_mem_tsupport_iff_eventuallyEq.mp hz).eq_of_nhds
    simp [he]

def inclusion : tests →ₗ[ℂ] H where
  toFun u := (in_L2 u.property).toLp u.val
  map_add' := by
    intro u v
    apply Lp.ext
    refine (in_L2 (u+v).property).coeFn_toLp.trans ?_
    refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
    filter_upwards [(in_L2 u.property).coeFn_toLp, (in_L2 v.property).coeFn_toLp] with z h1 h2
    simp [h1, h2]
  map_smul' := by
    intro a u
    apply Lp.ext
    refine (in_L2 (a • u).property).coeFn_toLp.trans ?_
    refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm
    filter_upwards [(in_L2 u.property).coeFn_toLp] with z h
    simp [h]

theorem w_stable (a : ℂ) {u : ℂ → ℂ} (hu : u ∈ tests) : W a u ∈ tests := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ u) := hu.1.fderiv_right (by simp)
  have hs : tsupport (W a u) ⊆ tsupport u := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro z hz
    by_contra h
    apply hz
    unfold W
    rw [(not_mem_tsupport_iff_eventuallyEq.mp h).fderiv_eq]
    simp
  exact ⟨contDiff_const.mul ((hd.clm_apply contDiff_const).add
    (contDiff_const.mul (hd.clm_apply contDiff_const))),
    hu.2.1.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans hu.2.2⟩

theorem mult_stable (g : ℂ → ℂ) (hg : ∀ z ∈ disk, ContDiffAt ℝ ∞ g z)
    {u : ℂ → ℂ} (hu : u ∈ tests) : (fun y => g y * u y) ∈ tests := by
  refine ⟨?_, hu.2.1.mul_left, tsupport_mul_subset_right.trans hu.2.2⟩
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ disk
  · exact (hg z hz).mul hu.1.contDiffAt
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [outside hu hz] with y hy
    simp [hy]

def w_op (a : ℂ) : tests →ₗ[ℂ] tests where
  toFun v := ⟨W a v.val, w_stable a v.property⟩
  map_add' := by
    intro u v
    apply Subtype.ext
    funext z
    exact w_add a (u.property.1.differentiable (by simp) z)
      (v.property.1.differentiable (by simp) z)
  map_smul' := by
    intro r v
    apply Subtype.ext
    funext z
    change W a (fun y => r * v.val y) z = r * W a v.val z
    rw [w_mul _ (differentiableAt_const _) (v.property.1.differentiable (by simp) z), w_const]
    ring

def mult_op (g : ℂ → ℂ) (hg : ∀ z ∈ disk, ContDiffAt ℝ ∞ g z) :
    tests →ₗ[ℂ] tests where
  toFun v := ⟨_, mult_stable g hg v.property⟩
  map_add' := by
    intro u v
    apply Subtype.ext
    funext z
    exact mul_add (g z) (u.val z) (v.val z)
  map_smul' := by
    intro r v
    apply Subtype.ext
    funext z
    exact mul_left_comm (g z) r (v.val z)

theorem invd_smooth (z : ℂ) (hz : z ∈ disk) :
    ContDiffAt ℝ ∞ (fun y => (d y)⁻¹) z := by
  have hi : ContDiffAt ℝ ∞ (fun y : ℂ => y) z := contDiffAt_id
  have hc : ContDiffAt ℝ ∞ (fun y : ℂ => conj y) z := conjCLE.contDiff.contDiffAt
  have hd : ContDiffAt ℝ ∞ d z := contDiffAt_const.sub (hi.mul hc)
  exact hd.inv (d_ne hz.2)

theorem coeff_smooth (z : ℂ) (hz : z ∈ disk) : ContDiffAt ℝ ∞ coeff z := by
  have hi : ContDiffAt ℝ ∞ (fun y : ℂ => y) z := contDiffAt_id
  have hc : ContDiffAt ℝ ∞ (fun y : ℂ => conj y) z := conjCLE.contDiff.contDiffAt
  exact ((contDiffAt_const.mul hi).mul (invd_smooth z hz)).add
    (hc.inv ((map_ne_zero _).mpr hz.1))

/-- The punctured-disk weak estimate. The only data condition is square
integrability of d*g for the actual singular weight. -/
theorem punctured_solution (g : ℂ → ℂ) (hg : MemLp (fun z => d z * g z) 2 μ) :
    ∃ A : H, (∫ z, ‖A z‖^2 ∂μ) ≤ (∫ z, ‖d z * g z‖^2 ∂μ) / 2 ∧
      ∀ v : ℂ → ℂ, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ disk →
        (∫ z, ⟪A z, T v z⟫_ℂ ∂μ) = ∫ z, ⟪g z, v z⟫_ℂ ∂μ := by
  have hsep : ∀ u v : tests, (∀ z ∈ disk, u.val z = v.val z) → u = v := by
    intro u v he
    apply Subtype.ext
    funext z
    by_cases hz : z ∈ disk
    · exact he z hz
    · exact (outside u.property hz).eq_of_nhds.trans (outside v.property hz).eq_of_nhds.symm
  obtain ⟨A, hA, h⟩ := solve_on_compact_tests tests.subtype inclusion (w_op (-I))
    (mult_op coeff coeff_smooth - w_op I) (mult_op (fun y => (d y)⁻¹) invd_smooth)
    (fun v _ _ => v.property.1.contDiffAt.of_le (by norm_cast))
    (fun v => v.property.2.2) (fun v => v.property.2.1)
    (fun v => (in_L2 v.property).coeFn_toLp) hsep
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) g _ hg.coeFn_toLp
  exact ⟨A, hA, fun v h1 h2 h3 => h ⟨v, h1, h2, h3⟩⟩

end
end HotSpots.DiskWeak


/-!
## Passage from weighted tests to the ordinary weak derivative
-/
namespace HotSpots.DiskWeak

open MeasureTheory Complex
open scoped InnerProductSpace ComplexConjugate ContDiff
open HotSpots.Wirtinger
noncomputable section

theorem weight_ne {z : ℂ} (hz : z ∈ disk) : weight z ≠ 0 := by
  exact mul_ne_zero (mul_ne_zero (d_ne hz.2) (d_ne hz.2))
    (inv_ne_zero (mul_ne_zero hz.1 ((map_ne_zero _).mpr hz.1)))

theorem inv_weight_smooth (z : ℂ) (hz : z ∈ disk) :
    ContDiffAt ℝ ∞ (fun y => (weight y)⁻¹) z := by
  have hi : ContDiffAt ℝ ∞ (fun y : ℂ => y) z := contDiffAt_id
  have hc : ContDiffAt ℝ ∞ (fun y : ℂ => conj y) z := conjCLE.contDiff.contDiffAt
  have hd : ContDiffAt ℝ ∞ d z := contDiffAt_const.sub (hi.mul hc)
  have hw : ContDiffAt ℝ ∞ weight z :=
    (hd.mul hd).mul ((hi.mul hc).inv (mul_ne_zero hz.1 ((map_ne_zero _).mpr hz.1)))
  exact hw.inv (weight_ne hz)

/-- Replacing v by v/w is legitimate even though w vanishes on the circle. -/
theorem unweight_test {v : ℂ → ℂ} (hv : v ∈ tests) :
    ∃ b ∈ tests, (fun z => weight z * b z) = v ∧
      (fun z => weight z * T b z) = fun z => -Db v z := by
  let b : ℂ → ℂ := fun z => (weight z)⁻¹ * v z
  have hb : b ∈ tests := mult_stable _ inv_weight_smooth hv
  have he : (fun z => weight z * b z) = v := by
    funext z
    by_cases hz : z ∈ disk
    · exact mul_inv_cancel_left₀ (weight_ne hz) _
    · have ho : v z = 0 := (outside hv hz).eq_of_nhds
      simp [b, ho]
  refine ⟨b, hb, he, ?_⟩
  funext z
  by_cases hz : z ∈ disk
  · rw [weighted_adjoint (hb.1.differentiable (by simp) z) hz.1 hz.2, he]
  · have h1 : b z = 0 := (outside hb hz).eq_of_nhds
    unfold T Db W
    rw [h1, (outside hb hz).fderiv_eq, (outside hv hz).fderiv_eq]
    simp

theorem weighted_to_area (A : ℂ → ℂ) {v : ℂ → ℂ} (hv : v ∈ tests) :
    (∫ z, ⟪A z,v z⟫_ℂ ∂μ) = ∫ z, ⟪A z, weight z * v z⟫_ℂ := by
  have hm : MeasurableSet disk := (measurableSet_singleton (0 : ℂ)).compl.inter
    (measurableSet_lt continuous_normSq.measurable measurable_const)
  have hn : Measurable (fun z => ENNReal.ofReal ((1 - normSq z)^2 / normSq z)) :=
    (((measurable_const.sub continuous_normSq.measurable).pow_const 2).div
      continuous_normSq.measurable).ennreal_ofReal
  unfold μ
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hn
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ hm, ← integral_indicator hm]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun z => ?_
  by_cases hz : z ∈ disk
  · simp only [Set.indicator_of_mem hz]
    rw [weight_real, ENNReal.toReal_ofReal, Complex.real_smul,
       RCLike.inner_apply, RCLike.inner_apply, mul_assoc]
    exact div_nonneg (sq_nonneg _) (normSq_nonneg _)
  · have ho : v z = 0 := (outside hv hz).eq_of_nhds
    simp [hz, ho]

/-- All integrals in the weak derivative identity use ordinary area.
Only the estimate and data hypothesis use the singular weight. -/
theorem area_solution (g : ℂ → ℂ) (hg : MemLp (fun z => d z * g z) 2 μ) :
    ∃ A : H, (∫ z, ‖A z‖^2 ∂μ) ≤ (∫ z, ‖d z * g z‖^2 ∂μ) / 2 ∧
      ∀ v : ℂ → ℂ, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ disk →
        (∫ z, ⟪A z, -Db v z⟫_ℂ) = ∫ z, ⟪g z, v z⟫_ℂ := by
  obtain ⟨A,hA,h⟩ := punctured_solution g hg
  refine ⟨A,hA,?_⟩
  intro v hv hc hs
  obtain ⟨b, hb, he, hT⟩ := unweight_test (v := v) ⟨hv,hc,hs⟩
  have ht : T b ∈ tests := tests.sub_mem (mult_stable _ coeff_smooth hb) (w_stable I hb)
  specialize h b hb.1 hb.2.1 hb.2.2
  rw [weighted_to_area _ ht, weighted_to_area _ hb] at h
  simpa only [show ∀ z, weight z * T b z = -Db v z from congrFun hT,
    show ∀ z, weight z * b z = v z from congrFun he] using h

end
end HotSpots.DiskWeak

namespace HotSpots.DiskWeak

open MeasureTheory Complex Filter
open scoped InnerProductSpace ContDiff Topology
open HotSpots.Wirtinger
noncomputable section

theorem area_norm_sq {ν : Measure ℂ} (f : ℂ → ℂ) (h : MemLp f 2 ν) :
    ‖h.toLp f‖^2 = ∫ z, ‖f z‖^2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp] with z hz
  rw [real_inner_self_eq_norm_sq, hz]

/-- Area estimate on the annulus carrying the derivative of a cutoff. -/
theorem collar_estimate {ν : Measure ℂ} {s : Set ℂ} {A b : ℂ → ℂ}
    (hA : MemLp A 2 (ν.restrict s)) (hb : MemLp b 2 (ν.restrict s)) :
    ‖∫ z in s, ⟪A z, b z⟫_ℂ ∂ν‖^2 ≤
      (∫ z in s, ‖A z‖^2 ∂ν) * (∫ z in s, ‖b z‖^2 ∂ν) := by
  have he : (∫ z in s, ⟪A z, b z⟫_ℂ ∂ν) = ⟪hA.toLp A, hb.toLp b⟫_ℂ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hA.coeFn_toLp, hb.coeFn_toLp] with z h1 h2
    rw [h1, h2]
  rw [he, ← area_norm_sq A hA, ← area_norm_sq b hb, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

/-- Any L²-bounded sequence of test errors carried by shrinking
measurable annuli pairs to zero with a fixed L² solution. -/
theorem collar_limit {ν : Measure ℂ} (s : ℕ → Set ℂ) (hs : ∀ n, MeasurableSet (s n))
    (hvan : ∀ᵐ z ∂ν, ∀ᶠ n in atTop, z ∉ s n)
    {A : ℂ → ℂ} {b : ℕ → ℂ → ℂ} (hA : MemLp A 2 ν)
    (hb : ∀ n, MemLp (b n) 2 (ν.restrict (s n)))
    {C : ℝ} (hc : ∀ n, (∫ z in s n, ‖b n z‖^2 ∂ν) ≤ C) :
    Tendsto (fun n => ∫ z in s n, ⟪A z, b n z⟫_ℂ ∂ν) atTop (𝓝 0) := by
  have hi := (memLp_two_iff_integrable_sq_norm hA.1).mp hA
  have hlim : Tendsto (fun n => ∫ z in s n, ‖A z‖^2 ∂ν) atTop (𝓝 0) := by
    have hh : Tendsto (fun n => ∫ z, (s n).indicator (fun y => ‖A y‖^2) z ∂ν)
        atTop (𝓝 (∫ _z : ℂ, (0 : ℝ) ∂ν)) := by
      apply tendsto_integral_of_dominated_convergence (fun z => ‖A z‖^2)
        (fun n => (hi.indicator (hs n)).1) hi
      · intro n
        refine Filter.Eventually.of_forall fun z => ?_
        by_cases hz : z ∈ s n
        · simp [hz, abs_of_nonneg (sq_nonneg ‖A z‖)]
        · simp [hz, sq_nonneg]
      · filter_upwards [hvan] with z hz
        apply tendsto_const_nhds.congr'
        filter_upwards [hz] with n hn
        simp [hn]
    simpa only [integral_indicator (hs _), integral_zero] using hh
  have hsq : Tendsto (fun n => ‖∫ z in s n, ⟪A z, b n z⟫_ℂ ∂ν‖^2)
      atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => sq_nonneg _)
      (g := fun n => (∫ z in s n, ‖A z‖^2 ∂ν) * C)
    · intro n
      exact (collar_estimate (hA.restrict (s n)) (hb n)).trans
        (mul_le_mul_of_nonneg_left (hc n) (integral_nonneg (fun _ => sq_nonneg _)))
    · simpa using hlim.mul_const C
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt

end
end HotSpots.DiskWeak

namespace HotSpots.DiskWeak

open MeasureTheory Complex Filter Metric
open scoped InnerProductSpace ContDiff Topology
noncomputable section

/-- Scaling in two dimensions gives an L² bound independent of the cutoff radius. -/
theorem cutoff_mass {r C : ℝ} (hr : 0 < r)
    {s : Set ℂ} (hs : MeasurableSet s) (hsub : s ⊆ closedBall 0 r)
    {b : ℂ → ℂ} (hb : Continuous b) (hsize : ∀ z ∈ s, ‖b z‖ ≤ C / r) :
    MemLp b 2 (volume.restrict s) ∧
      (∫ z in s, ‖b z‖^2) ≤ volume.real (closedBall (0 : ℂ) 1) * C^2 := by
  have hf : volume (closedBall (0 : ℂ) r) < ⊤ := measure_closedBall_lt_top
  haveI : IsFiniteMeasure (volume.restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_of_le_of_lt (measure_mono hsub) hf⟩
  have h2 : MemLp b 2 (volume.restrict s) :=
    MemLp.of_bound hb.aestronglyMeasurable (C / r)
      ((ae_restrict_mem hs).mono fun z hz => hsize z hz)
  refine ⟨h2, ?_⟩
  calc
    (∫ z in s, ‖b z‖^2) ≤ ∫ _z in s, (C / r)^2 := by
      apply setIntegral_mono_on ((memLp_two_iff_integrable_sq_norm h2.1).mp h2)
        (integrable_const _) hs
      exact fun z hz => pow_le_pow_left₀ (norm_nonneg _) (hsize z hz) _
    _ ≤ volume.real (closedBall (0 : ℂ) r) * (C / r)^2 := by
      rw [setIntegral_const, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right (measureReal_mono hsub hf.ne) (sq_nonneg _)
    _ = _ := by
      rw [Measure.addHaar_real_closedBall' _ _ hr.le, Module.finrank_eq_card_basis Complex.basisOneI, Fintype.card_fin]
      field_simp
      ring


/-- Uniform O(1/r) cutoff errors in shrinking disks pair to zero with L² fields. -/
theorem shrinking_cutoff_limit (r : ℕ → ℝ) (hr : ∀ n, 0 < r n)
    (hr0 : Tendsto r atTop (𝓝 0)) (s : ℕ → Set ℂ) (hs : ∀ n, MeasurableSet (s n))
    (hsub : ∀ n, s n ⊆ closedBall 0 (r n))
    {A : ℂ → ℂ} (hA : MemLp A 2 volume)
    {b : ℕ → ℂ → ℂ} (hb : ∀ n, Continuous (b n))
    {C : ℝ} (hc : ∀ n, ∀ z ∈ s n, ‖b n z‖ ≤ C / r n) :
    Tendsto (fun n => ∫ z in s n, ⟪A z, b n z⟫_ℂ) atTop (𝓝 0) := by
  have h := fun n => cutoff_mass (hr n) (hs n) (hsub n) (hb n) (hc n)
  apply collar_limit s hs _ hA (fun n => (h n).1) (fun n => (h n).2)
  have hne : ∀ᵐ z : ℂ, z ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using (measure_singleton (μ := (volume : Measure ℂ)) (0 : ℂ))
  filter_upwards [hne] with z hz
  filter_upwards [hr0.eventually (gt_mem_nhds (dist_pos.mpr hz))] with n hn
  exact fun hn' => (not_le.mpr hn) (mem_closedBall.mp (hsub n hn'))

end
end HotSpots.DiskWeak


/-! A weighted Hardy estimate on every truncated ray. -/
namespace HotSpots.Ray
open MeasureTheory Set

/-- No value or limit of f at 1 is used. The derivative is continuous
on the truncation, as for each real component of the smooth interior field. -/
theorem weighted_hardy {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hb : b < 1)
    (h : ∀ r ∈ Icc a b, HasDerivAt f (g r) r)
    (hg : ContinuousOn g (Icc a b)) :
    (∫ r in a..b, (f r)^2) ≤ 2*(1-a)*(f a)^2 +
      4 * ∫ r in a..b, (1-r)^2*(g r)^2 := by
  have hf : ContinuousOn f (Icc a b) :=
    fun x hx => (h x hx).continuousAt.continuousWithinAt
  let K := fun r => (1-r)*(f r)^2
  let V := fun r => -(1:ℝ)*(f r)^2+(1-r)*(2*(f r)*(g r))
  have hkv : ∀ r ∈ uIcc a b, HasDerivAt K (V r) r := by
    rw [uIcc_of_le hab]
    intro r hr
    have h1 := (hasDerivAt_id' r).const_sub (1:ℝ)
    have h2 := (h r hr).mul (h r hr)
    unfold K V
    simp only [sq]
    convert h1.mul h2 using 1; ring
  have hc : ContinuousOn V (Icc a b) := by
    unfold V
    exact (continuousOn_const.mul (hf.pow 2)).add
      ((continuousOn_const.sub continuousOn_id).mul ((continuousOn_const.mul hf).mul hg))
  have hv : IntervalIntegrable V volume a b :=
    ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hab])
  have hr := intervalIntegral.integral_eq_sub_of_hasDerivAt hkv hv
  have hsq : IntervalIntegrable (fun r => (f r)^2) volume a b :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hab]; exact hf.pow 2)
  have hwt : IntervalIntegrable (fun r => (1-r)^2*(g r)^2) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact ((continuousOn_const.sub continuousOn_id).pow 2).mul (hg.pow 2)
  have hineq := intervalIntegral.integral_mono_on hab hv
    ((hsq.const_mul (-(1:ℝ)/2)).add (hwt.const_mul 2)) (by
      intro r _
      dsimp [V]
      nlinarith only [sq_nonneg (f r - 2*(1-r)*g r)])
  rw [intervalIntegral.integral_add (hsq.const_mul _) (hwt.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hr] at hineq
  have hn : 0 ≤ K b := mul_nonneg (sub_nonneg.mpr hb.le) (sq_nonneg _)
  unfold K at hineq hn
  linarith

open Filter Topology
/-- The derivative energy on the half-open collar forces unweighted
square integrability all the way to the missing endpoint. -/
theorem collar_integrable {f g : ℝ → ℝ} {a : ℝ} (ha : a < 1)
    (h : ∀ r ∈ Ico a 1, HasDerivAt f (g r) r) (hg : ContinuousOn g (Ico a 1))
    (he : IntegrableOn (fun r => (1-r)^2*(g r)^2) (Ioc a 1)) :
    IntegrableOn (fun r => (f r)^2) (Ioc a 1) := by
  let b := fun n : ℕ => 1 - (1-a)/((n:ℝ)+1)
  have hb : ∀ n, a ≤ b n ∧ b n < 1 := by
    intro n
    have ht : 0 < (n:ℝ)+1 := by positivity
    unfold b
    constructor
    · rw [le_sub_comm, div_le_iff₀ ht]
      nlinarith [mul_nonneg (sub_nonneg.mpr ha.le) (Nat.cast_nonneg (α:=ℝ) n)]
    · exact sub_lt_self _ (div_pos (sub_pos.mpr ha) ht)
  have ht : Tendsto b atTop (𝓝 1) := by
    have hh : Tendsto (fun n : ℕ => (1-a)/((n:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun n : ℕ => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)) tendsto_natCast_atTop_atTop)
    simpa [b] using (tendsto_const_nhds (x := (1:ℝ))).sub hh
  have hsub : ∀ n, Icc a (b n) ⊆ Ico a 1 :=
    fun n _ he' => ⟨he'.1, he'.2.trans_lt (hb n).2⟩
  have hf : ContinuousOn f (Ico a 1) :=
    fun x hx => (h x hx).continuousAt.continuousWithinAt
  apply integrableOn_Ioc_of_intervalIntegral_norm_bounded_right
    (I := 2*(1-a)*(f a)^2 + 4 * ∫ r in Ioc a 1, (1-r)^2*(g r)^2)
    (fun n => ((hf.mono (hsub n)).pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self) ht
  filter_upwards with n
  simp only [Real.norm_of_nonneg (sq_nonneg _)]
  have hw := weighted_hardy (hb n).1 (hb n).2
    (fun r hr => h r (hsub n hr)) (hg.mono (hsub n))
  rw [intervalIntegral.integral_of_le (hb n).1, intervalIntegral.integral_of_le (hb n).1] at hw
  have hm := setIntegral_mono_set he (ae_of_all _ (fun r =>
    mul_nonneg (sq_nonneg _) (sq_nonneg _))) (Filter.Eventually.of_forall
      (show Ioc a (b n) ⊆ Ioc a 1 from Ioc_subset_Ioc le_rfl (hb n).2.le))
  exact hw.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm (by norm_num)))

end HotSpots.Ray


namespace HotSpots.Stokes
open MeasureTheory Set
noncomputable section
abbrev Pt := ℝ × ℝ
abbrev Diff := Pt →L[ℝ] ℝ

/-- Green's formula for the Jacobian of a planar map on a rectangle.
The first component vanishes on its four sides. The gradient of the
second has commuting mixed partials. -/
theorem jacobian_zero {a b : Pt} (hle : a ≤ b)
    (u vx vy : Pt → ℝ) (du dx dy : Pt → Diff)
    (hu : ∀ p, HasFDerivAt u (du p) p) (hx : ∀ p, HasFDerivAt vx (dx p) p)
    (hy : ∀ p, HasFDerivAt vy (dy p) p)
    (hcomm : ∀ p, dx p (0,1) = dy p (1,0))
    (h0 : ∀ x, u (x,a.2) = 0) (h1 : ∀ x, u (x,b.2) = 0)
    (h2 : ∀ y, u (a.1,y) = 0) (h3 : ∀ y, u (b.1,y) = 0)
    (hi : IntegrableOn (fun p => du p (1,0)*vy p - du p (0,1)*vx p) (Icc a b)) :
    (∫ p in Icc a b, du p (1,0)*vy p - du p (0,1)*vx p) = 0 := by
  let f := fun p => u p * vy p
  let g := fun p => -(u p * vx p)
  let df := fun p => u p • dy p + vy p • du p
  let dg := fun p => -(u p • dx p + vx p • du p)
  have hf : ∀ p, HasFDerivAt f (df p) p := fun p => (hu p).mul (hy p)
  have hg : ∀ p, HasFDerivAt g (dg p) p := fun p => ((hu p).mul (hx p)).neg
  have he : (fun p => df p (1,0) + dg p (0,1)) =
      (fun p => du p (1,0)*vy p - du p (0,1)*vx p) := by
    funext p
    simp only [df, dg, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.neg_apply, smul_eq_mul, hcomm p]
    ring
  have h := integral_divergence_prod_Icc_of_hasFDerivWithinAt_off_countable_of_le
    f g df dg a b hle ∅ countable_empty
    (fun p _ => (hf p).continuousAt.continuousWithinAt)
    (fun p _ => (hg p).continuousAt.continuousWithinAt)
    (fun p _ => hf p) (fun p _ => hg p) (by rwa [he])
  rw [he] at h
  simpa [f, g, h0, h1, h2, h3] using h

def eplus (ux uy vx vy : ℝ) := ((ux + vy)^2 + (vx - uy)^2)/4
def eminus (ux uy vx vy : ℝ) := ((ux - vy)^2 + (vx + uy)^2)/4

/-- The two Wirtinger energies have equal integrals on compact tests. -/
theorem wirtinger_integrals {a b : Pt} (hle : a ≤ b)
    (u vx vy : Pt → ℝ) (du dx dy : Pt → Diff)
    (hu : ∀ p, HasFDerivAt u (du p) p) (hx : ∀ p, HasFDerivAt vx (dx p) p)
    (hy : ∀ p, HasFDerivAt vy (dy p) p)
    (hcomm : ∀ p, dx p (0,1) = dy p (1,0))
    (h0 : ∀ x, u (x,a.2) = 0) (h1 : ∀ x, u (x,b.2) = 0)
    (h2 : ∀ y, u (a.1,y) = 0) (h3 : ∀ y, u (b.1,y) = 0)
    (hp : IntegrableOn (fun p => eplus (du p (1,0)) (du p (0,1)) (vx p) (vy p)) (Icc a b))
    (hn : IntegrableOn (fun p => eminus (du p (1,0)) (du p (0,1)) (vx p) (vy p)) (Icc a b)) :
    (∫ p in Icc a b, eplus (du p (1,0)) (du p (0,1)) (vx p) (vy p)) =
      ∫ p in Icc a b, eminus (du p (1,0)) (du p (0,1)) (vx p) (vy p) := by
  have he : (fun p => eplus (du p (1,0)) (du p (0,1)) (vx p) (vy p) -
      eminus (du p (1,0)) (du p (0,1)) (vx p) (vy p)) =
      (fun p => du p (1,0)*vy p - du p (0,1)*vx p) := by
    funext p
    unfold eplus eminus
    ring
  rw [← sub_eq_zero, ← integral_sub hp hn, he]
  apply jacobian_zero hle u vx vy du dx dy hu hx hy hcomm h0 h1 h2 h3
  rw [← he]
  exact hp.sub hn
end
end HotSpots.Stokes


/-! Disk integrals, including the singular radial factor. Functions P and Q
are the split components. The derivative identity is obtained below by
passage to the limit from compact tests. -/
namespace HotSpots.Split
open MeasureTheory Complex Filter
open scoped ComplexConjugate Topology
noncomputable section
def U (z p q : ℂ) := z * p + conj z * q
def plus (z p q : ℂ) := z^2 * p + q
def minus (z p q : ℂ) := p + conj z ^ 2 * q
def x₁ (z p q : ℂ) := (plus z p q + minus z p q) / 2
def x₂ (z p q : ℂ) := (plus z p q - minus z p q) / (2*I)
def d (z : ℂ) : ℝ := 1 - normSq z
def w (z : ℂ) := d z ^ 2 / normSq z
def gain (z p q : ℂ) (m : ℝ) := d z ^ 2 * m * (normSq p + normSq q) / 2
def rhs (z p q : ℂ) (m : ℝ) := w z * d z ^ 2 * m ^ 2 * normSq (U z p q) / 2

theorem pair_mass (z p q : ℂ) (m : ℝ) :
    m * (normSq (x₁ z p q) + normSq (x₂ z p q)) =
      m * normSq (U z p q) + gain z p q m := by
  unfold x₁ x₂
  rw [Disk.multiplier_average]
  unfold plus minus U gain d
  linarith only [congrArg (fun a : ℝ => m * a) (Disk.mass_identity z p q)]

theorem strict_gain (z p q : ℂ) {m : ℝ} (hm : 0 ≤ m) (hz : normSq z ≤ 1) :
    d z ^ 2 * m * normSq (U z p q) ≤ 4 * gain z p q m := by
  have hc := Disk.cauchy_bound z p q
  have hk := mul_le_mul_of_nonneg_right hz (add_nonneg (normSq_nonneg p) (normSq_nonneg q))
  have ht : normSq (U z p q) ≤ 2*(normSq p + normSq q) := by
    unfold U
    linarith
  unfold gain
  linarith only [mul_le_mul_of_nonneg_left ht (mul_nonneg (sq_nonneg (d z)) hm)]

theorem rhs_cap (z p q : ℂ) {m : ℝ} (hm : 0 ≤ m)
    (hc : d z ^ 2 * m ≤ 28/33) :
    rhs z p q m ≤ 2 * (28/33) * gain z p q m := by
  by_cases hz : normSq z = 0
  · have h : 0 ≤ gain z p q m := by
      unfold gain
      exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hm)
        (add_nonneg (normSq_nonneg _) (normSq_nonneg _))) (by norm_num)
    unfold rhs w
    rw [hz, div_zero, zero_mul, zero_mul, zero_mul, zero_div]
    exact mul_nonneg (by norm_num) h
  have hp := (normSq_nonneg z).lt_of_ne (Ne.symm hz)
  have he := Disk.weighted_bound_disk z p q (d z) m hm hc
  apply le_of_mul_le_mul_left _ hp
  unfold rhs w U gain
  rw [show normSq z * (d z ^ 2 / normSq z * d z ^ 2 * m ^ 2 *
      normSq (z*p+conj z*q) / 2) =
      d z^2 * (d z ^ 2 * m ^ 2 * normSq (z*p+conj z*q) / 2) by
        rw [div_eq_mul_inv]
        calc
          _ = (normSq z * (normSq z)⁻¹) *
            (d z^2 * (d z ^ 2 * m ^ 2 * normSq (z*p+conj z*q) / 2)) := by ring
          _ = _ := by rw [mul_inv_cancel₀ hz, one_mul]]
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg (d z))]

/-- Integrated form of the two-field lemma. ν can be area measure on the
unit disk. The derivative hypotheses are the adjoint estimate and the
second difference identity, and are the only differential inputs here. -/
theorem comparison {ν : Measure ℂ} {m : ℂ → ℝ} {P Q : ℂ → ℂ}
    {t tx r : ℝ}
    (hz : ∀ᵐ z ∂ν, normSq z ≤ 1)
    (hm : ∀ᵐ z ∂ν, 0 ≤ m z)
    (hc : ∀ᵐ z ∂ν, d z ^ 2 * m z ≤ 28/33)
    (hu : Integrable (fun z => m z * normSq (U z (P z) (Q z))) ν)
    (hg : Integrable (fun z => gain z (P z) (Q z) (m z)) ν)
    (hw : Integrable (fun z => d z^2 * m z * normSq (U z (P z) (Q z))) ν)
    (hr : Integrable (fun z => rhs z (P z) (Q z) (m z)) ν)
    (hadj : r ≤ ∫ z, rhs z (P z) (Q z) (m z) ∂ν)
    (hder : tx - t = r / 2) :
    ∃ B : ℝ, 0 ≤ B ∧
      (∫ z, m z * (normSq (x₁ z (P z) (Q z)) + normSq (x₂ z (P z) (Q z))) ∂ν) =
        (∫ z, m z * normSq (U z (P z) (Q z)) ∂ν) + B ∧
      tx ≤ t + 28/33 * B ∧
      (∫ z, d z^2 * m z * normSq (U z (P z) (Q z)) ∂ν) ≤ 4 * B := by
  let b := fun z => gain z (P z) (Q z) (m z)
  refine ⟨∫ z, b z ∂ν, ?_, ?_, ?_, ?_⟩
  · apply integral_nonneg_of_ae
    filter_upwards [hm] with z h
    exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) h)
      (add_nonneg (normSq_nonneg _) (normSq_nonneg _))) (by norm_num)
  · simp only [pair_mass, b, integral_add hu hg]
  · have he := integral_mono_ae hr (hg.const_mul (2 * (28/33 : ℝ))) (by
      filter_upwards [hm,hc] with z h k
      exact rhs_cap z (P z) (Q z) h k)
    rw [integral_const_mul] at he
    unfold b
    linarith
  · have he := integral_mono_ae hw (hg.const_mul 4) (by
      filter_upwards [hm,hz] with z h k
      exact strict_gain z (P z) (Q z) h k)
    rw [integral_const_mul] at he
    exact he
end
end HotSpots.Split

namespace HotSpots.Cutoff
open MeasureTheory Complex Filter
open scoped ComplexConjugate Topology
open HotSpots.Split
noncomputable section

/-- Combined integrand, in which the individual derivative terms cancel
their unweighted leading terms at the boundary. -/
def diff (z p t v : ℂ) : ℝ :=
  normSq (2*z*p+z^2*t) + normSq t - 2*normSq (p+z*t) - d z^2 * normSq v

theorem cross (a p : ℂ) (r : ℝ) :
    normSq ((r:ℂ)*a+p) = r^2 * normSq a + normSq p + 2*r*(a*conj p).re := by
  simp [Complex.normSq_apply]
  ring

theorem majorant (z p t v : ℂ) (hz : normSq z ≤ 1) :
    |diff z p t v| ≤ 4 * (normSq p + d z^2 * (normSq t+normSq v)) := by
  have h1 := cross (z*t) p (d z)
  have h2 := cross (z*t) p (-d z)
  have he : diff z p t v = d z^2 * normSq t - 4*d z*(z*t*conj p).re +
      (4*normSq z - 2)*normSq p - d z^2 * normSq v := by
    unfold diff d
    rw [Disk.derivative_identity]
  rw [he, abs_le]
  rw [normSq_mul] at h1 h2
  have ha := normSq_nonneg ((d z:ℂ)*(z*t)+p)
  have hb := normSq_nonneg (((-d z:ℝ):ℂ)*(z*t)+p)
  rw [h1] at ha
  rw [h2, neg_sq] at hb
  have hp := mul_le_mul_of_nonneg_right hz (normSq_nonneg p)
  have hp0 := mul_nonneg (normSq_nonneg z) (normSq_nonneg p)
  have ht := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hz
    (normSq_nonneg t)) (sq_nonneg (d z))
  have ht0 := mul_nonneg (sq_nonneg (d z)) (normSq_nonneg t)
  have hv0 := mul_nonneg (sq_nonneg (d z)) (normSq_nonneg v)
  constructor <;> linarith only [hp,hp0,ht,ht0,hv0,ha,hb]

/-- The three compact-test integration identities imply a single integral
identity. They are used only for the approximants, never for the limit. -/
theorem compact_difference {ν : Measure ℂ} (P T V : ℂ → ℂ)
    (hi0 : Integrable (fun z => normSq (T z)) ν)
    (hi1 : Integrable (fun z => normSq (P z + z*T z)) ν)
    (hi2 : Integrable (fun z => normSq (2*z*P z+z^2*T z)) ν)
    (hj0 : Integrable (fun z => normSq (V z)) ν)
    (hj1 : Integrable (fun z => normSq z * normSq (V z)) ν)
    (hj2 : Integrable (fun z => normSq z^2 * normSq (V z)) ν)
    (h0 : (∫ z, normSq (T z) ∂ν) = ∫ z, normSq (V z) ∂ν)
    (h1 : (∫ z, normSq (P z+z*T z) ∂ν) = ∫ z, normSq z * normSq (V z) ∂ν)
    (h2 : (∫ z, normSq (2*z*P z+z^2*T z) ∂ν) = ∫ z, normSq z^2 * normSq (V z) ∂ν) :
    (∫ z, diff z (P z) (T z) (V z) ∂ν) = 0 := by
  have he : (fun z => d z^2 * normSq (V z)) = (fun z =>
      normSq z^2 * normSq (V z) + normSq (V z) - 2*(normSq z * normSq (V z))) := by
    funext z
    unfold d
    ring
  have hj : Integrable (fun z => d z^2 * normSq (V z)) ν := by
    rw [he]
    exact (hj2.add hj0).sub (hj1.const_mul 2)
  unfold diff
  erw [integral_sub ((hi2.add hi0).sub (hi1.const_mul 2)) hj,
    integral_sub (hi2.add hi0) (hi1.const_mul 2), integral_add hi2 hi0,
    integral_const_mul, h2, h1, h0, he,
    integral_sub (hj2.add hj0) (hj1.const_mul 2), integral_add hj2 hj0,
    integral_const_mul, sub_self]

/-- Domination is needed only in the weighted norm. The cutoff sequences
need only stabilize pointwise in the interior. -/
theorem weighted_limit {ν : Measure ℂ} {P T V : ℂ → ℂ} {P' T' V' : ℕ → ℂ → ℂ}
    {g : ℂ → ℝ} (hg : Integrable g ν)
    (hz : ∀ᵐ z ∂ν, normSq z ≤ 1)
    (hm : ∀ n, AEStronglyMeasurable (fun z => diff z (P' n z) (T' n z) (V' n z)) ν)
    (hc : ∀ n, (∫ z, diff z (P' n z) (T' n z) (V' n z) ∂ν) = 0)
    (hb : ∀ n, ∀ᵐ z ∂ν, normSq (P' n z) +
      d z^2 * (normSq (T' n z) + normSq (V' n z)) ≤ g z)
    (he : ∀ᵐ z ∂ν, ∀ᶠ n in atTop, P' n z = P z ∧ T' n z = T z ∧ V' n z = V z) :
    (∫ z, diff z (P z) (T z) (V z) ∂ν) = 0 := by
  have hlim : Tendsto (fun n => ∫ z, diff z (P' n z) (T' n z) (V' n z) ∂ν)
      atTop (𝓝 (∫ z, diff z (P z) (T z) (V z) ∂ν)) := by
    apply tendsto_integral_of_dominated_convergence (fun z => 4*g z) hm (hg.const_mul 4)
    · intro n
      filter_upwards [hz,hb n] with z h k
      rw [Real.norm_eq_abs]
      exact (majorant _ _ _ _ h).trans (mul_le_mul_of_nonneg_left k (by norm_num))
    · filter_upwards [he] with z hz'
      apply tendsto_const_nhds.congr'
      filter_upwards [hz'] with n hn
      simp only [hn.1, hn.2.1, hn.2.2]
  exact tendsto_nhds_unique hlim (by simpa only [hc] using
    (tendsto_const_nhds (f:=atTop (α:=ℕ)) (x:=(0:ℝ))))
end
end HotSpots.Cutoff


namespace HotSpots.Interior
open MeasureTheory Metric Set Filter Topology

/-!
## Interior and boundary consequences on the actual Euclidean plane

We use ℂ as a two-dimensional real inner product space. The norm of the real
Fréchet derivative of a scalar function equals the norm of its gradient.
All integrals use ordinary two-dimensional volume restricted to the domain.
-/

noncomputable def density (u : ℂ → ℝ) (x : ℂ) : ℝ :=
  ‖fderiv ℝ u x‖ ^ 2

noncomputable def weighted (u : ℂ → ℝ) (h : ℂ → ℂ) (x : ℂ) : ℝ :=
  (1 - ‖h x‖ ^ 2)^2 * density u x

/-- A map into the open disk preserves positivity of the integrated energy. -/
theorem weighted_pos {Ω : Set ℂ} (ho : IsOpen Ω) {u : ℂ → ℝ} {h : ℂ → ℂ}
    (hdisk : ∀ x ∈ Ω, ‖h x‖ < 1)
    (hi : IntegrableOn (weighted u h) Ω volume)
    (hen : 0 < ∫ x in Ω, density u x) :
    0 < ∫ x in Ω, weighted u h x := by
  have hn : 0 ≤ weighted u h := fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  refine lt_of_le_of_ne (integral_nonneg hn) ?_
  intro hz
  have hw := (integral_eq_zero_iff_of_nonneg hn hi).mp hz.symm
  have ha : density u =ᵐ[volume.restrict Ω] 0 := by
    filter_upwards [hw, ae_restrict_mem ho.measurableSet] with x hx hΩ
    change (1 - ‖h x‖ ^ 2)^2 * density u x = 0 at hx
    have hp : 0 < 1 - ‖h x‖^2 := by nlinarith [hdisk x hΩ, norm_nonneg (h x)]
    exact (mul_eq_zero.mp hx).resolve_left (pow_pos hp 2).ne'
  have hzero : (∫ x in Ω, density u x) = 0 := by rw [integral_congr_ae ha]; simp
  exact hen.ne' hzero

/-- Positivity of the physical gradient, conditional on the main inequality
of the paper. No pointwise nonvanishing is assumed. -/
theorem derivative_ne_zero {Ω : Set ℂ} (ho : IsOpen Ω) {u : ℂ → ℝ} {h : ℂ → ℂ}
    {p : ℂ} {U : ℝ} (hU : 0 < U)
    (hdisk : ∀ x ∈ Ω, ‖h x‖ < 1)
    (hi : IntegrableOn (weighted u h) Ω volume)
    (hen : 0 < ∫ x in Ω, density u x)
    (hest : (∫ x in Ω, weighted u h x) / (1000 * U) ≤ ‖fderiv ℝ u p‖) :
    fderiv ℝ u p ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le
    (div_pos (weighted_pos ho hdisk hi hen) (by positivity)) hest)

/-- Every interior critical point is excluded, hence so are both kinds of
local extremum. -/
theorem no_local_extremum {u : ℂ → ℝ} {p : ℂ} (h : fderiv ℝ u p ≠ 0) :
    ¬ IsLocalExtr u p := fun he => h he.fderiv_eq_zero

/-- The ε-core is chosen using distance from the complement. -/
def core (Ω : Set ℂ) (ε : ℝ) : Set ℂ := {p | ε ≤ infDist p Ωᶜ}

/-- The boundary layer itself uses distance from the topological frontier. -/
def layer (Ω : Set ℂ) (ε : ℝ) : Set ℂ := {p ∈ Ω | infDist p (frontier Ω) < ε}

theorem core_subset (Ω : Set ℂ) {ε : ℝ} (he : 0 < ε) : core Ω ε ⊆ Ω := by
  intro x hx
  change ε ≤ infDist x Ωᶜ at hx
  by_contra h
  rw [infDist_zero_of_mem (show x ∈ Ωᶜ from h)] at hx
  exact (not_le.mpr he) hx

/-- Compactness follows from finite area even when the domain is unbounded.
A compact inner approximation misses less area than a single ε-ball. -/
theorem compact_core {Ω : Set ℂ} (ho : IsOpen Ω) (ha : volume Ω ≠ ⊤)
    {ε : ℝ} (he : 0 < ε) : IsCompact (core Ω ε) := by
  obtain ⟨K, _, hK, htail⟩ := ho.measurableSet.exists_isCompact_diff_lt ha
    (measure_ball_pos volume (0 : ℂ) he).ne'
  obtain ⟨r, hr⟩ := (isBounded_iff_subset_ball (0 : ℂ)).mp hK.isBounded
  refine isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_le continuous_const (continuous_infDist_pt Ωᶜ), ?_⟩
  refine (isBounded_iff_subset_ball (0 : ℂ)).mpr ⟨ε+r, ?_⟩
  intro x hx
  by_contra h
  have hsub : ball x ε ⊆ Ω \ K := by
    intro y hy
    have hball : y ∈ ball x (infDist x Ωᶜ) :=
      ball_subset_ball (show ε ≤ infDist x Ωᶜ from hx) hy
    refine ⟨ball_infDist_compl_subset hball, ?_⟩
    intro hyK
    apply h
    exact mem_ball.mpr (lt_of_le_of_lt (dist_triangle x y 0)
      (add_lt_add (by rw [dist_comm]; exact mem_ball.mp hy) (mem_ball.mp (hr hyK))))
  have hm := measure_mono (μ := volume) hsub
  rw [Measure.addHaar_ball_center] at hm
  exact (not_le.mpr htail) hm

theorem outside_core {Ω : Set ℂ} {ε : ℝ} (he : 0 < ε) {x : ℂ} (hx : x ∈ Ω)
    (hn : x ∉ core Ω ε) : x ∈ layer Ω ε := by
  refine ⟨hx, ?_⟩
  by_cases h : Ω = univ
  · simpa [h] using he
  obtain ⟨y, hy, heq⟩ := exists_mem_frontier_infDist_compl_eq_dist hx h
  exact lt_of_le_of_lt (infDist_le_dist_of_mem hy)
    (by rw [← heq]; exact lt_of_not_ge hn)

/-- Each interior value has larger and smaller witnesses in any given
boundary layer. This form does not require finite suprema. -/
theorem layer_witnesses {Ω : Set ℂ} (ho : IsOpen Ω) (ha : volume Ω ≠ ⊤)
    {u : ℂ → ℝ} (hc : ContinuousOn u Ω)
    (hn : ∀ p ∈ Ω, fderiv ℝ u p ≠ 0)
    {ε : ℝ} (he : 0 < ε) {x : ℂ} (hx : x ∈ Ω) :
    (∃ y ∈ layer Ω ε, u x ≤ u y) ∧ (∃ y ∈ layer Ω ε, u y ≤ u x) := by
  by_cases h : x ∈ core Ω ε
  · have hs := core_subset Ω he
    have hk := compact_core ho ha he
    obtain ⟨a, ham, hamax⟩ := hk.exists_isMaxOn ⟨x, h⟩ (hc.mono hs)
    obtain ⟨b, hbm, hbmin⟩ := hk.exists_isMinOn ⟨x, h⟩ (hc.mono hs)
    constructor
    · by_contra! hh
      have hmax : IsMaxOn u Ω a := by
        refine isMaxOn_iff.mpr ?_
        intro y hy
        by_cases hk' : y ∈ core Ω ε
        · exact isMaxOn_iff.mp hamax y hk'
        · exact (hh y (outside_core he hy hk')).le.trans (isMaxOn_iff.mp hamax x h)
      exact hn a (hs ham) (hmax.isLocalMax (ho.mem_nhds (hs ham))).fderiv_eq_zero
    · by_contra! hh
      have hmin : IsMinOn u Ω b := by
        refine isMinOn_iff.mpr ?_
        intro y hy
        by_cases hk' : y ∈ core Ω ε
        · exact isMinOn_iff.mp hbmin y hk'
        · exact (isMinOn_iff.mp hbmin x h).trans (hh y (outside_core he hy hk')).le
      exact hn b (hs hbm) (hmin.isLocalMin (ho.mem_nhds (hs hbm))).fderiv_eq_zero
  · exact ⟨⟨x, outside_core he hx h, le_rfl⟩, ⟨x, outside_core he hx h, le_rfl⟩⟩

/-- The two boundary equalities in extended real numbers. -/
theorem layer_extrema {Ω : Set ℂ} (ho : IsOpen Ω) (ha : volume Ω ≠ ⊤)
    {u : ℂ → ℝ} (hc : ContinuousOn u Ω)
    (hn : ∀ p ∈ Ω, fderiv ℝ u p ≠ 0)
    {ε : ℝ} (he : 0 < ε) :
    (⨆ x ∈ layer Ω ε, (u x : EReal)) = (⨆ x ∈ Ω, (u x : EReal)) ∧
    (⨅ x ∈ layer Ω ε, (u x : EReal)) = (⨅ x ∈ Ω, (u x : EReal)) := by
  constructor
  · apply le_antisymm
    · exact iSup₂_le fun x hx => le_iSup₂ (f := fun y (_ : y ∈ Ω) => (u y : EReal)) x hx.1
    · refine iSup₂_le fun x hx => ?_
      obtain ⟨y, hy, hxy⟩ := (layer_witnesses ho ha hc hn he hx).1
      exact (EReal.coe_le_coe_iff.mpr hxy).trans
        (le_iSup₂ (f := fun y (_ : y ∈ layer Ω ε) => (u y : EReal)) y hy)
  · apply le_antisymm
    · refine le_iInf₂ fun x hx => ?_
      obtain ⟨y, hy, hyx⟩ := (layer_witnesses ho ha hc hn he hx).2
      exact le_trans (iInf₂_le (f := fun y (_ : y ∈ layer Ω ε) => (u y : EReal)) y hy)
        (EReal.coe_le_coe_iff.mpr hyx)
    · exact le_iInf₂ fun x hx => iInf₂_le (f := fun y (_ : y ∈ Ω) => (u y : EReal)) x hx.1

/-- When taken on a linear family of real functions differentiable at p,
the real Fréchet derivative at p is a linear map into the real dual plane. -/
noncomputable def evalDeriv (S : Submodule ℝ (ℂ → ℝ)) (p : ℂ)
    (hd : ∀ u : S, DifferentiableAt ℝ (u : ℂ → ℝ) p) : S →ₗ[ℝ] (ℂ →ₗ[ℝ] ℝ) where
  toFun u := (fderiv ℝ (u : ℂ → ℝ) p).toLinearMap
  map_add' u v := by
    change (fderiv ℝ (fun z => u.val z + v.val z) p).toLinearMap = _
    rw [fderiv_add (hd u) (hd v)]
    rfl
  map_smul' c u := by
    change (fderiv ℝ (fun z => c • u.val z) p).toLinearMap = _
    rw [fderiv_const_smul (hd u)]
    rfl

/-- At most two independent real modes, with no assumption of finite
dimensionality of the source subspace. -/
theorem dimension_bound (S : Submodule ℝ (ℂ → ℝ)) (p : ℂ)
    (hd : ∀ u : S, DifferentiableAt ℝ (u : ℂ → ℝ) p)
    (hn : ∀ u : S, u ≠ 0 → fderiv ℝ (u : ℂ → ℝ) p ≠ 0) :
    Function.Injective (evalDeriv S p hd) ∧ FiniteDimensional ℝ S ∧ Module.finrank ℝ S ≤ 2 := by
  have hinj : Function.Injective (evalDeriv S p hd) := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro u hu
    by_contra hb
    apply hn u hb
    ext z
    exact DFunLike.congr_fun hu z
  refine ⟨hinj, FiniteDimensional.of_injective _ hinj, ?_⟩
  have h := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_linearMap, Complex.finrank_real_complex, Module.finrank_self, mul_one] at h
  exact h

/-- The weighted Bochner integral is well-defined using only the finite
Dirichlet energy, interior C¹ regularity, and continuity of the disk map. -/
theorem weighted_integrable {Ω : Set ℂ} (ho : IsOpen Ω)
    {u : ℂ → ℝ} (hu : ContDiffOn ℝ 1 u Ω)
    (hen : 0 < ∫ x in Ω, density u x) {h : ℂ → ℂ}
    (hc : ContinuousOn h Ω) (hdisk : ∀ x ∈ Ω, ‖h x‖ < 1) :
    IntegrableOn (weighted u h) Ω volume := by
  have hi : Integrable (density u) (volume.restrict Ω) :=
    by_contra fun hn => hen.ne' (integral_undef hn)
  have hw : ContinuousOn (weighted u h) Ω :=
    ((continuousOn_const.sub (hc.norm.pow 2)).pow 2).mul
      ((hu.continuousOn_fderiv_of_isOpen ho le_rfl).norm.pow 2)
  apply hi.mono' (hw.aestronglyMeasurable ho.measurableSet)
  filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
  have hle : (1 - ‖h x‖^2)^2 ≤ 1 := by
    have hl : 0 ≤ 1 - ‖h x‖^2 := by nlinarith [hdisk x hx, norm_nonneg (h x)]
    nlinarith [sq_nonneg ‖h x‖]
  have hx' : 0 ≤ density u x := sq_nonneg _
  rw [Real.norm_of_nonneg (show 0 ≤ weighted u h x from mul_nonneg (sq_nonneg _) hx')]
  exact mul_le_of_le_one_left hx' hle

/-- Corollaries 1.2 and 1.3 from the positive mode energy identity and the
pointwise estimate of Theorem 1.1. The layer equalities hold for every
positive thickness, hence also as the thickness decreases to zero. -/
theorem hot_spots_from_estimate {Ω : Set ℂ} (ho : IsOpen Ω) (ha : volume Ω ≠ ⊤)
    {u : ℂ → ℝ} (hu : ContDiffOn ℝ 1 u Ω)
    {μ : ℝ} (hμ : 0 < μ)
    (hmass : 0 < ∫ x in Ω, (u x)^2)
    (henergy : (∫ x in Ω, density u x) = μ * ∫ x in Ω, (u x)^2)
    (hest : ∀ p ∈ Ω, ∃ h : ℂ → ℂ, ContinuousOn h Ω ∧ (∀ x ∈ Ω, ‖h x‖ < 1) ∧
      (∫ x in Ω, weighted u h x) / (1000 * Real.sqrt (∫ x in Ω, (u x)^2)) ≤
        ‖fderiv ℝ u p‖) :
    (∀ p ∈ Ω, fderiv ℝ u p ≠ 0 ∧ ¬ IsLocalExtr u p) ∧
    (∀ ε > 0, (⨆ x ∈ layer Ω ε, (u x : EReal)) = (⨆ x ∈ Ω, (u x : EReal)) ∧
      (⨅ x ∈ layer Ω ε, (u x : EReal)) = (⨅ x ∈ Ω, (u x : EReal))) := by
  have hen : 0 < ∫ x in Ω, density u x := by rw [henergy]; exact mul_pos hμ hmass
  have hn : ∀ p ∈ Ω, fderiv ℝ u p ≠ 0 := by
    intro p hp
    obtain ⟨h, hc, hdisk, hi⟩ := hest p hp
    exact derivative_ne_zero ho (Real.sqrt_pos.mpr hmass) hdisk
      (weighted_integrable ho hu hen hc hdisk) hen hi
  exact ⟨fun p hp => ⟨hn p hp, no_local_extremum (hn p hp)⟩,
    fun _ he => layer_extrema ho ha hu.continuousOn hn he⟩

/-- The compact-core argument in Section 6. Once the scaled heat
derivatives converge uniformly on each compact set, all late-time
critical points lie in every prescribed boundary layer. -/
theorem critical_points_escape {Ω : Set ℂ} (ho : IsOpen Ω) (ha : volume Ω ≠ ⊤)
    {u : ℂ → ℝ} (hu : ContDiffOn ℝ 1 u Ω) (hn : ∀ p ∈ Ω, fderiv ℝ u p ≠ 0)
    (μ : ℝ) (v : ℝ → ℂ → ℝ)
    (hc : ∀ K : Set ℂ, K ⊆ Ω → IsCompact K →
      TendstoUniformlyOn (fun (t : ℝ) x => Real.exp (μ*t) • fderiv ℝ (v t) x)
        (fderiv ℝ u) atTop K)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in atTop, ∀ p ∈ Ω, fderiv ℝ (v t) p = 0 → p ∈ layer Ω ε := by
  have hk := compact_core ho ha he
  have hs := core_subset Ω he
  obtain ⟨δ, hδ, hlow⟩ := hk.exists_forall_le'
    ((hu.continuousOn_fderiv_of_isOpen ho le_rfl).norm.mono hs)
    (fun p hp => norm_pos_iff.mpr (hn p (hs hp)))
  filter_upwards [tendstoUniformlyOn_iff.mp (hc _ hs hk) δ hδ] with t ht p hp hz
  apply outside_core he hp
  intro hcore
  have hd := ht p hcore
  rw [hz, smul_zero, dist_zero_right] at hd
  exact (not_le.mpr hd) (hlow p hcore)


/-- The precise two boundary limits in Question 2, once critical
points have been excluded. Either extremum can be infinite. -/
theorem layer_limits {Ω : Set ℂ} (ho : IsOpen Ω) (ha : volume Ω ≠ ⊤)
    {u : ℂ → ℝ} (hc : ContinuousOn u Ω) (hn : ∀ p ∈ Ω, fderiv ℝ u p ≠ 0) :
    Tendsto (fun ε => ⨆ x ∈ layer Ω ε, (u x : EReal)) (𝓝[>] (0 : ℝ))
      (𝓝 (⨆ x ∈ Ω, (u x : EReal))) ∧
    Tendsto (fun ε => ⨅ x ∈ layer Ω ε, (u x : EReal)) (𝓝[>] (0 : ℝ))
      (𝓝 (⨅ x ∈ Ω, (u x : EReal))) := by
  constructor
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε he
    exact (layer_extrema ho ha hc hn he).1.symm
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε he
    exact (layer_extrema ho ha hc hn he).2.symm

/-- Convergence of the positive minimum in Corollary 6.1 from compact
uniform convergence of the rescaled derivatives. The operator-theoretic
and interior regularity inputs for that convergence are external. -/
theorem scaled_minimum {K : Set ℂ} (hk : IsCompact K) (hne : K.Nonempty)
    {u : ℂ → ℝ} (hu : ContinuousOn (fderiv ℝ u) K)
    (hn : ∀ p ∈ K, fderiv ℝ u p ≠ 0)
    (μ : ℝ) (v : ℝ → ℂ → ℝ)
    (hv : ∀ t > 0, ContinuousOn (fderiv ℝ (v t)) K)
    (hc : TendstoUniformlyOn (fun (t : ℝ) x => Real.exp (μ*t) • fderiv ℝ (v t) x)
        (fderiv ℝ u) atTop K) :
    ∃ a ∈ K, IsMinOn (fun p => ‖fderiv ℝ u p‖) K a ∧ 0 < ‖fderiv ℝ u a‖ ∧
      ∃ b : ℝ → ℂ, (∀ t > 0, b t ∈ K ∧ IsMinOn (fun p => ‖fderiv ℝ (v t) p‖) K (b t)) ∧
        Tendsto (fun t => Real.exp (μ*t) * ‖fderiv ℝ (v t) (b t)‖) atTop
          (𝓝 ‖fderiv ℝ u a‖) := by
  obtain ⟨a, ha, hmin⟩ := hk.exists_isMinOn hne hu.norm
  refine ⟨a, ha, hmin, norm_pos_iff.mpr (hn a ha), ?_⟩
  have hall : ∀ t : ℝ, ∃ b : ℂ, 0 < t →
      b ∈ K ∧ IsMinOn (fun p => ‖fderiv ℝ (v t) p‖) K b := by
    intro t
    by_cases h : 0 < t
    · obtain ⟨b, hb, hm⟩ := hk.exists_isMinOn hne (hv t h).norm
      exact ⟨b, fun _ => ⟨hb, hm⟩⟩
    · exact ⟨a, fun ht => (h ht).elim⟩
  choose b hb using hall
  refine ⟨b, hb, Metric.tendsto_nhds.mpr ?_⟩
  intro ε he
  filter_upwards [eventually_gt_atTop (0 : ℝ), tendstoUniformlyOn_iff.mp hc ε he] with t ht hclose
  obtain ⟨hbmem, hbmin⟩ := hb t ht
  have hnrm : ∀ p ∈ K, |‖fderiv ℝ u p‖ - Real.exp (μ*t)*‖fderiv ℝ (v t) p‖| < ε := by
    intro p hp
    have hr := hclose p hp
    rw [dist_eq_norm] at hr
    have hr' := lt_of_le_of_lt (abs_norm_sub_norm_le _ _) hr
    rw [norm_smul (Real.exp (μ*t)) (fderiv ℝ (v t) p), Real.norm_of_nonneg (Real.exp_pos _).le] at hr'
    exact hr'
  rw [Real.dist_eq, abs_lt]
  have h1 := isMinOn_iff.mp hmin (b t) hbmem
  have h2 := mul_le_mul_of_nonneg_left (isMinOn_iff.mp hbmin a ha) (Real.exp_pos (μ*t)).le
  have h3 := abs_lt.mp (hnrm a ha)
  have h4 := abs_lt.mp (hnrm (b t) hbmem)
  constructor <;> linarith


/-- For bounded domains with continuous boundary values both extrema
exist on the closure and every extremizer is on the frontier. -/
theorem boundary_attainment {Ω : Set ℂ} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hne : Ω.Nonempty) {u : ℂ → ℝ} (hc : ContinuousOn u (closure Ω))
    (hn : ∀ p ∈ Ω, fderiv ℝ u p ≠ 0) :
    (∃ a ∈ frontier Ω, IsMinOn u (closure Ω) a) ∧
    (∃ b ∈ frontier Ω, IsMaxOn u (closure Ω) b) ∧
    (∀ p ∈ closure Ω, IsExtrOn u (closure Ω) p → p ∈ frontier Ω) := by
  have hfront : ∀ p ∈ closure Ω, IsExtrOn u (closure Ω) p → p ∈ frontier Ω := by
    intro p hp he
    refine ⟨hp, ?_⟩
    intro hi
    have hm := interior_subset hi
    exact no_local_extremum (hn p hm)
      (he.isLocalExtr (mem_of_superset (ho.mem_nhds hm) subset_closure))
  obtain ⟨a, ha, hmin⟩ := hb.isCompact_closure.exists_isMinOn hne.closure hc
  obtain ⟨b, ha', hmax⟩ := hb.isCompact_closure.exists_isMaxOn hne.closure hc
  exact ⟨⟨a, hfront a ha hmin.isExtr, hmin⟩, ⟨b, hfront b ha' hmax.isExtr, hmax⟩, hfront⟩

/-- The compact-set estimate of Corollary 5.1 from continuity of the
moduli of the normalized disk maps and the pointwise comparison. -/
theorem compact_gradient_bound {Ω K : Set ℂ} (ho : IsOpen Ω)
    (hk : IsCompact K) (hne : K.Nonempty) (hs : K ⊆ Ω)
    {u : ℂ → ℝ} (hu : ContDiffOn ℝ 1 u Ω) (hen : 0 < ∫ x in Ω, density u x)
    {U : ℝ} (hU : 0 < U) (h : ℂ → ℂ → ℂ)
    (hc : ∀ p ∈ K, ContinuousOn (h p) Ω)
    (hjoint : ContinuousOn (fun y : ℂ × ℂ => ‖h y.1 y.2‖) (K ×ˢ K))
    (hdisk : ∀ p ∈ K, ∀ x ∈ Ω, ‖h p x‖ < 1)
    (hest : ∀ p ∈ K, (∫ x in Ω, weighted u (h p) x) / (1000 * U) ≤ ‖fderiv ℝ u p‖) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
      (∀ p ∈ K, ∀ x ∈ K, ‖h p x‖ ≤ q) ∧
      (∀ p ∈ K, ((1-q^2)^2 * ∫ x in K, density u x) / (1000 * U) ≤ ‖fderiv ℝ u p‖) := by
  obtain ⟨y, hy, hmax⟩ := (hk.prod hk).exists_isMaxOn (hne.prod hne) hjoint
  let q := ‖h y.1 y.2‖
  have hq : q < 1 := hdisk y.1 hy.1 y.2 (hs hy.2)
  have hq0 : 0 ≤ q := norm_nonneg _
  have hup : ∀ p ∈ K, ∀ x ∈ K, ‖h p x‖ ≤ q :=
    fun p hp x hx => isMaxOn_iff.mp hmax (p,x) ⟨hp,hx⟩
  refine ⟨q, hq0, hq, hup, ?_⟩
  intro p hp
  have hw := weighted_integrable ho hu hen (hc p hp) (hdisk p hp)
  have hi : IntegrableOn (density u) Ω volume :=
    by_contra fun hn => hen.ne' (integral_undef hn)
  apply le_trans _ (hest p hp)
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← integral_const_mul]
  refine le_trans ?_ (setIntegral_mono_set hw
    (Eventually.of_forall (fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    (Eventually.of_forall fun _ => @hs _))
  refine setIntegral_mono_on ((hi.mono_set hs).const_mul _) (hw.mono_set hs)
    hk.measurableSet ?_
  intro x hx
  apply mul_le_mul_of_nonneg_right _ (show 0 ≤ density u x from sq_nonneg _)
  have hq2 : 0 ≤ 1 - q^2 := by nlinarith
  exact pow_le_pow_left₀ hq2 (sub_le_sub_left
    (pow_le_pow_left₀ (norm_nonneg _) (hup p hp x hx) 2) 1) 2

end HotSpots.Interior


namespace HotSpots.Heat
open MeasureTheory Filter Topology

/-- A numerical bound valid even at the lower spectral endpoint.
It needs no positive distance from the endpoint. -/
theorem graph_multiplier_bound {μ x t : ℝ} (hx : μ ≤ x) (ht : 1 ≤ t) :
    (1 + x^2) * Real.exp (-(t*(x-μ))) ≤ 5 + 2*μ^2 := by
  have h : 0 ≤ x - μ := sub_nonneg.mpr hx
  have h1 : x - μ ≤ t * (x - μ) := le_mul_of_one_le_left h ht
  have h2 := Real.pow_div_factorial_le_exp (x - μ) h 2
  norm_num [Nat.factorial] at h2
  have h3 := Real.exp_le_exp.mpr h1
  have h4 : 1 ≤ Real.exp (t*(x-μ)) := by
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (h.trans h1)
  have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 1+2*μ^2 by positivity)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  nlinarith only [h2, h3, h5, sq_nonneg (x - 2*μ)]

/-- The scalar spectral integral for the squared graph norm tends to
zero after projecting away the atom at μ. The input is the finite
spectral measure of the remainder. There is no upper spectral cutoff
or lower bound on the positive distances x - μ. -/
theorem graph_multiplier_tendsto (μ : ℝ) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hs : ∀ᵐ x ∂ν, μ < x) :
    Tendsto (fun t : ℝ => ∫ x, ((1+x^2)*Real.exp (-(t*(x-μ))))^2 ∂ν)
      atTop (𝓝 0) := by
  let F : ℝ → ℝ → ℝ := fun t x => ((1+x^2)*Real.exp (-(t*(x-μ))))^2
  have hm : ∀ᶠ t in atTop, AEStronglyMeasurable (F t) ν := by
    apply Eventually.of_forall
    intro t
    have hc : Continuous (F t) := by
      unfold F
      fun_prop
    exact hc.aestronglyMeasurable
  have hb : ∀ᶠ t in atTop, ∀ᵐ x ∂ν, ‖F t x‖ ≤ (5 + 2*μ^2)^2 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    filter_upwards [hs] with x hx
    rw [Real.norm_of_nonneg (show 0 ≤ F t x from sq_nonneg _)]
    exact pow_le_pow_left₀ (by positivity) (graph_multiplier_bound hx.le ht) 2
  have hl : ∀ᵐ x ∂ν, Tendsto (fun t => F t x) atTop (𝓝 0) := by
    filter_upwards [hs] with x hx
    have hd : Tendsto (fun t : ℝ => t*(x-μ)) atTop atTop :=
      tendsto_id.atTop_mul_const (sub_pos.mpr hx)
    have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp hd
    simpa [F, Function.comp_def] using (he.const_mul (1+x^2)).pow 2
  have hw := tendsto_integral_filter_of_dominated_convergence
    (f := fun _ => (0 : ℝ)) (fun _ => (5+2*μ^2)^2) hm hb (integrable_const _) hl
  simpa only [integral_zero] using hw

end HotSpots.Heat


/-!
## Five estimates for the plane-wave correction

The fields are actual complex L² vectors over a disk measure. The first
family is multiplied by the square root of the mass density, the second
family represents complex derivatives. The pointwise multiplication
identities and norm identifications are inputs. The contraction bounds,
triangle estimates and numerical constants are consequences.
-/
namespace HotSpots.Wave
open MeasureTheory
noncomputable section

abbrev Scalar (ν : Measure ℂ) := Lp ℂ 2 ν
abbrev Pair (ν : Measure ℂ) := Lp (EuclideanSpace ℂ (Fin 2)) 2 ν

/-- Γ multiplies by the pair of coordinate functions. The operator Ld
multiplies by the boundary factor. K represents the part of the product
derivative in which the coordinate functions are differentiated. -/
structure Data (N M T Mx Tx My Ty D L s : ℝ) where
  ν : Measure ℂ
  disk : ∀ᵐ z ∂ν, ‖z‖^2 ≤ 1
  F : Scalar ν
  V : Scalar ν
  dF : Scalar ν
  dV : Scalar ν
  c : ℂ
  X : Pair ν
  dX : Pair ν
  K : Pair ν
  Γ : Scalar ν →ₗ[ℂ] Pair ν
  Ld : Scalar ν →ₗ[ℂ] Scalar ν
  coord : ∀ w, ∀ᵐ z ∂ν, ‖(Γ w) z‖^2 = ‖z‖^2 * ‖w z‖^2
  loc : ∀ w, ∀ᵐ z ∂ν, ‖(Ld w) z‖^2 = (1 - ‖z‖^2)^2 * ‖w z‖^2
  mass_cap : ‖V‖^2 ≤ Real.pi * (28/33)
  deriv_id : ‖dV‖^2 = ‖V‖^2
  coord_deriv : ‖K‖^2 = Real.pi / 2
  base_mass : N = ‖F‖
  base_deriv : N = ‖dF‖
  mass : M = ‖F - c • V‖
  deriv : T = ‖dF - c • dV‖
  pair_mass : Mx = ‖X‖
  pair_deriv : Tx = ‖dX‖
  restored_mass : My = ‖X + c • Γ V‖
  restored_deriv : Ty = ‖dX + c • (Γ dV + K)‖
  weighted : D = ‖Ld F‖^2
  localized : L = ‖Ld (F - c • V)‖^2
  scale : s = 5/3 * ‖c‖

variable {N M T Mx Tx My Ty D L s : ℝ}

theorem contraction {E G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup G]
    {ν : Measure ℂ} (w : Lp E 2 ν) (v : Lp G 2 ν)
    (hle : ∀ᵐ z ∂ν, ‖v z‖^2 ≤ ‖w z‖^2) : ‖v‖ ≤ ‖w‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hle] with z hz
  nlinarith [norm_nonneg (w z)]

namespace Data
variable (a : Data N M T Mx Tx My Ty D L s)

theorem gamma_le (w : Scalar a.ν) : ‖a.Γ w‖ ≤ ‖w‖ := by
  apply contraction
  filter_upwards [a.disk, a.coord w] with z hz hw
  rw [hw]
  exact mul_le_of_le_one_left (sq_nonneg _) hz

theorem local_le (w : Scalar a.ν) : ‖a.Ld w‖ ≤ ‖w‖ := by
  apply contraction
  filter_upwards [a.disk, a.loc w] with z hz hw
  rw [hw]
  apply mul_le_of_le_one_left (sq_nonneg _)
  nlinarith [sq_nonneg ‖z‖]

theorem wave_size : ‖a.V‖ ≤ 5/3 := by
  nlinarith [a.mass_cap,Real.pi_lt_d2]

theorem derivative_size : ‖a.dV‖ ≤ 5/3 := by
  nlinarith [a.deriv_id,a.mass_cap,Real.pi_lt_d2]

theorem coordinate_size : ‖a.K‖ ≤ 5/3 := by
  nlinarith [a.coord_deriv,Real.pi_lt_d2]

include a

theorem wave₁ : N ≤ M+s := by
  simp only [a.base_mass,a.mass,a.scale]
  rw [mul_comm (5/3 : ℝ)]
  have h := norm_add_le (a.F - a.c • a.V) (a.c • a.V)
  rw [sub_add_cancel,norm_smul] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left a.wave_size (norm_nonneg _)))

theorem wave₂ : T ≤ N+s := by
  simp only [a.base_deriv,a.deriv,a.scale]
  rw [mul_comm (5/3 : ℝ)]
  apply (norm_sub_le _ _).trans
  rw [norm_smul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left a.derivative_size (norm_nonneg _))

theorem wave₃ : Mx ≤ My+s := by
  simp only [a.pair_mass,a.restored_mass,a.scale]
  rw [mul_comm (5/3 : ℝ)]
  have h := norm_sub_le (a.X + a.c • a.Γ a.V) (a.c • a.Γ a.V)
  rw [add_sub_cancel_right,norm_smul] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((a.gamma_le a.V).trans a.wave_size) (norm_nonneg _)))

theorem wave₄ : Ty ≤ Tx+2*s := by
  simp only [a.restored_deriv,a.pair_deriv,a.scale]
  apply (norm_add_le _ _).trans
  rw [norm_smul,show 2 * (5/3 * ‖a.c‖) = ‖a.c‖ * (5/3+5/3) by ring]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add ((a.gamma_le a.dV).trans a.derivative_size)
      a.coordinate_size)) (norm_nonneg _))

theorem wave₅ : Real.sqrt D ≤ Real.sqrt L+s := by
  simp only [a.weighted,a.localized,a.scale]
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _),mul_comm (5/3 : ℝ),map_sub,map_smul]
  have h := norm_add_le (a.Ld a.F - a.c • a.Ld a.V) (a.c • a.Ld a.V)
  rw [sub_add_cancel,norm_smul] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((a.local_le a.V).trans a.wave_size) (norm_nonneg _)))

end Data
end
end HotSpots.Wave


namespace HotSpots.Transfer
open MeasureTheory Complex HotSpots.Split HotSpots.Flux HotSpots.Flux.Plane
open scoped Topology InnerProductSpace ContDiff
noncomputable section

def area : Measure ℂ := volume.restrict {z | normSq z < 1}

abbrev Good (g : ℂ → ℂ) := MemLp (fun z => Wirtinger.d z * g z) 2 DiskWeak.μ

/-- Select a solution before introducing the factors P and Q. -/
def solution (g : ℂ → ℂ) (hg : Good g) : DiskWeak.H :=
  Classical.choose (DiskWeak.area_solution g hg)

theorem solution_weak (g : ℂ → ℂ) (hg : Good g) (v : ℂ → ℂ)
    (h : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) (hs : tsupport v ⊆ DiskWeak.disk) :
    (∫ z, ⟪solution g hg z, -Wirtinger.Db v z⟫_ℂ) = ∫ z, ⟪g z, v z⟫_ℂ :=
  (Classical.choose_spec (DiskWeak.area_solution g hg)).2 v h hc hs

def correction (g : ℂ → ℂ) (hg : Good g) := ∫ z, ‖solution g hg z‖^2 ∂DiskWeak.μ

theorem cost_bound {m : ℂ → ℝ} {P Q g : ℂ → ℂ} (hg : Good g)
    (he : ∀ z : ℂ, normSq z < 1 → g z = -(m z : ℂ) * U z (P z) (Q z)) :
    correction g hg ≤ ∫ z, rhs z (P z) (Q z) (m z) ∂area := by
  apply le_trans (Classical.choose_spec (DiskWeak.area_solution g hg)).1
  apply le_of_eq
  have hm : MeasurableSet DiskWeak.disk := (measurableSet_singleton (0 : ℂ)).compl.inter
    (measurableSet_lt continuous_normSq.measurable measurable_const)
  have ha : MeasurableSet {z : ℂ | normSq z < 1} :=
    measurableSet_lt continuous_normSq.measurable measurable_const
  have hn : Measurable (fun z => ENNReal.ofReal ((1 - normSq z)^2 / normSq z)) :=
    (((measurable_const.sub continuous_normSq.measurable).pow_const 2).div
      continuous_normSq.measurable).ennreal_ofReal
  unfold DiskWeak.μ area
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hn
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ hm, ← integral_indicator hm,
    ← integral_indicator ha, ← integral_div]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun z => ?_
  dsimp only
  by_cases hz : normSq z < 1
  · rw [Set.indicator_of_mem (show z ∈ {z : ℂ | normSq z < 1} from hz)]
    by_cases h : z = 0
    · subst z
      simp [DiskWeak.disk, rhs, w]
    rw [Set.indicator_of_mem (show z ∈ DiskWeak.disk from ⟨h,hz⟩),
      ENNReal.toReal_ofReal (div_nonneg (sq_nonneg _) (normSq_nonneg _)), smul_eq_mul,
      he z hz, Wirtinger.d_eq, ← Complex.normSq_eq_norm_sq, normSq_mul, normSq_mul,
      normSq_neg, normSq_ofReal, normSq_ofReal]
    unfold rhs w d
    ring
  · have ha' : z ∉ {z : ℂ | normSq z < 1} := hz
    have hd : z ∉ DiskWeak.disk := fun h => hz h.2
    rw [Set.indicator_of_not_mem ha', Set.indicator_of_not_mem hd, zero_div]

end
end HotSpots.Transfer


namespace HotSpots.Transfer
open MeasureTheory Complex HotSpots.Split HotSpots.Flux HotSpots.Flux.Plane Filter
open scoped Topology
noncomputable section

/-- The cutoffs need only agree eventually at each interior point.
The compactly supported energy identity is a proof obligation on each
approximant. The desired limiting identity is derived below. -/
structure DerivativeData (P : ℂ → ℂ) (T Tx R : ℝ) where
  t : ℂ → ℂ
  v : ℂ → ℂ
  Pn : ℕ → ℂ → ℂ
  tn : ℕ → ℂ → ℂ
  vn : ℕ → ℂ → ℂ
  b : ℂ → ℝ
  ib : Integrable b area
  meas : ∀ n, AEStronglyMeasurable
    (fun z => Cutoff.diff z (Pn n z) (tn n z) (vn n z)) area
  compact : ∀ n, (∫ z, Cutoff.diff z (Pn n z) (tn n z) (vn n z) ∂area) = 0
  bound : ∀ n, ∀ᵐ z ∂area, normSq (Pn n z) +
    d z^2 * (normSq (tn n z) + normSq (vn n z)) ≤ b z
  agree : ∀ᵐ z ∂area, ∀ᶠ n in atTop, Pn n z = P z ∧ tn n z = t z ∧ vn n z = v z
  iX : Integrable (fun z => normSq (2*z*P z+z^2*t z)+normSq (t z)) area
  iU : Integrable (fun z => normSq (P z+z*t z)) area
  iA : Integrable (fun z => d z^2 * normSq (v z)) area
  eX : (∫ z, normSq (2*z*P z+z^2*t z)+normSq (t z) ∂area) = 2*Tx^2
  eU : (∫ z, normSq (P z+z*t z) ∂area) = T^2
  eA : (∫ z, d z^2 * normSq (v z) ∂area) = R

theorem stokes_limit {P : ℂ → ℂ} {T Tx R : ℝ} (a : DerivativeData P T Tx R)
    (hz : ∀ᵐ z ∂area, normSq z ≤ 1) : Tx^2 - T^2 = R/2 := by
  have hi := Cutoff.weighted_limit a.ib hz a.meas a.compact a.bound a.agree
  unfold Cutoff.diff at hi
  erw [integral_sub (a.iX.sub (a.iU.const_mul 2)) a.iA,
    integral_sub a.iX (a.iU.const_mul 2), integral_const_mul, a.eX, a.eU, a.eA] at hi
  linarith only [hi]

/-- Weak tests for the two fields on the original physical domain.
The mass and derivative identities identify their pullbacks. -/
structure FieldData (Ω : Set ℂ) (μ My Ty : ℝ) where
  Y : Fin 2 → Field (volume.restrict Ω)
  divY : Fin 2 → Scalar (volume.restrict Ω)
  curlY : Fin 2 → Scalar (volume.restrict Ω)
  e : Scalar (volume.restrict Ω)
  ne : e ≠ 0
  const : (e,0) ∈ fullGraph Ω (volume.restrict Ω)
  gap : MeanZeroBound (fullGraph Ω (volume.restrict Ω)) e μ
  dirichlet : ∀ p ∈ zeroGraph Ω (volume.restrict Ω), μ * ‖p.1‖^2 ≤ ‖p.2‖^2
  potential : HasPotential (zeroGraph Ω (volume.restrict Ω))
    (fullGraph Ω (volume.restrict Ω)) (rotate (volume.restrict Ω))
  div : ∀ i, WeakDiv (zeroGraph Ω (volume.restrict Ω)) (Y i) (divY i)
  curl : ∀ i, WeakCurl (fullGraph Ω (volume.restrict Ω))
    (rotate (volume.restrict Ω)) (Y i) (curlY i)
  mass : 4 * My^2 = μ * (‖Y 0‖^2 + ‖Y 1‖^2)
  deriv : 4 * Ty^2 = (‖divY 0‖^2 + ‖curlY 0‖^2) + (‖divY 1‖^2 + ‖curlY 1‖^2)

theorem restored_energy {Ω : Set ℂ} {μ My Ty : ℝ} (hμ : 0 < μ)
    (a : FieldData Ω μ My Ty) : My^2 ≤ Ty^2 := by
  have h (i : Fin 2) := planar_energy Ω (volume.restrict Ω) hμ a.potential a.dirichlet
    (representatives a.ne a.const a.gap) (a.div i) (a.curl i)
  linarith only [h 0, h 1, a.mass, a.deriv]

end
end HotSpots.Transfer


namespace HotSpots.Transfer
open MeasureTheory Complex HotSpots.Split HotSpots.Interior
open scoped Topology
noncomputable section

/-!
The next theorem assembles the disk estimates without assuming the main
gradient inequality or any of its geometric consequences. Its hypotheses
are the remaining comparison data at **one** point. The assertions about
existence of these data for all modes of all admissible domains are not
formalized here. All correction bounds are stated before introducing the
unknown mass gain B.
-/


theorem disk_support : ∀ᵐ z ∂area, normSq z ≤ 1 := by
  filter_upwards [ae_restrict_mem
    (measurableSet_lt continuous_normSq.measurable
      (measurable_const (a := (1:ℝ))))] with z hz
  exact le_of_lt hz

def mass (m : ℂ → ℝ) (P Q : ℂ → ℂ) :=
  ∫ z, m z * normSq (U z (P z) (Q z)) ∂area
def pairMass (m : ℂ → ℝ) (P Q : ℂ → ℂ) :=
  ∫ z, m z * (normSq (x₁ z (P z) (Q z)) + normSq (x₂ z (P z) (Q z))) ∂area
def localized (m : ℂ → ℝ) (P Q : ℂ → ℂ) :=
  ∫ z, d z^2*m z*normSq (U z (P z) (Q z)) ∂area

/-- P, Q represent U = zP + conjugate(z)Q. Scalar letters M and T
are square roots of the mass and derivative integrals. Subscripts x
stand for the two comparison fields before restoring the plane wave,
and y for the same pair after the correction. The correction is defined using
the selected weighted weak solution of the first-order equation. -/
structure ComparisonData (Ω : Set ℂ) (u : ℂ → ℝ) (μ : ℝ) (p : ℂ) where
  h : ℂ → ℂ
  cont : ContinuousOn h Ω
  maps : ∀ x ∈ Ω, ‖h x‖ < 1
  centre : h p = 0
  onto : Set.BijOn h Ω {z | ‖z‖ < 1}
  holomorphic : DifferentiableOn ℂ h Ω
  inverse : ℂ → ℂ
  inv_left : Set.LeftInvOn inverse h Ω
  inv_right : Set.RightInvOn inverse h {z | ‖z‖ < 1}
  inv_holo : DifferentiableOn ℂ inverse {z | ‖z‖ < 1}
  m : ℂ → ℝ
  conformal_mass : ∀ z : ℂ, ‖z‖ < 1 → m z = μ / 4 * ‖deriv inverse z‖^2
  g : ℂ → ℂ
  good : Good g
  P : ℂ → ℂ
  Q : ℂ → ℂ
  nonneg : ∀ᵐ z ∂area, 0 ≤ m z
  cap : ∀ᵐ z ∂area, d z ^ 2 * m z ≤ 28/33
  imass : Integrable (fun z => m z * normSq (U z (P z) (Q z))) area
  igain : Integrable (fun z => gain z (P z) (Q z) (m z)) area
  iloc : Integrable (fun z => d z^2 * m z * normSq (U z (P z) (Q z))) area
  irhs : Integrable (fun z => rhs z (P z) (Q z) (m z)) area
  N : ℝ
  M : ℝ
  T : ℝ
  Mx : ℝ
  Tx : ℝ
  My : ℝ
  Ty : ℝ
  D : ℝ
  s : ℝ
  hm : 0 ≤ M
  ht : 0 ≤ T
  hmx : 0 ≤ Mx
  htx : 0 ≤ Tx
  hty : 0 ≤ Ty
  base : N = μ * Real.sqrt (∫ x in Ω, (u x)^2) / 2
  changeVar : D = μ * (∫ x in Ω, weighted u h x) / 4
  scale : s = 5/3 * ‖fderiv ℝ u p‖
  Mdef : M^2 = mass m P Q
  MXdef : Mx^2 = pairMass m P Q
  forcing : ∀ z : ℂ, normSq z < 1 → g z = -(m z : ℂ) * U z (P z) (Q z)
  cutoffs : DerivativeData P T Tx (correction g good)
  fields : FieldData Ω μ My Ty
  wave : HotSpots.Wave.Data N M T Mx Tx My Ty D (localized m P Q) s

/-- Estimate at one interior point from the comparison data. The fact
that the localized physical energy is bounded by the total energy is
derived by integral monotonicity. -/
theorem estimate {Ω : Set ℂ} {u : ℂ → ℝ} {μ : ℝ} {p : ℂ}
    (ho : IsOpen Ω) (hu : ContDiffOn ℝ 1 u Ω) (hμ : 0 < μ)
    (hpos : 0 < ∫ x in Ω, (u x)^2)
    (he : (∫ x in Ω, density u x) = μ * ∫ x in Ω, (u x)^2)
    (c : ComparisonData Ω u μ p) :
    (∫ x in Ω, weighted u c.h x) / (1000 * Real.sqrt (∫ x in Ω, (u x)^2)) ≤
      ‖fderiv ℝ u p‖ := by
  have hen : 0 < ∫ x in Ω, density u x := by rw [he]; exact mul_pos hμ hpos
  have hi : IntegrableOn (density u) Ω :=
    by_contra fun hn => hen.ne' (integral_undef hn)
  have hw := weighted_integrable ho hu hen c.cont c.maps
  have hwi := weighted_pos ho c.maps hw hen
  have hle : (∫ x in Ω, weighted u c.h x) ≤ ∫ x in Ω, density u x := by
    apply setIntegral_mono_on hw hi ho.measurableSet
    intro x hx
    have hq : 0 ≤ 1 - ‖c.h x‖^2 := by nlinarith [c.maps x hx, norm_nonneg (c.h x)]
    have hq' : (1 - ‖c.h x‖^2)^2 ≤ 1 := by nlinarith [sq_nonneg ‖c.h x‖]
    exact mul_le_of_le_one_left (sq_nonneg _) hq'
  have hcap : c.D ≤ c.N^2 := by
    rw [c.changeVar, c.base, div_pow, mul_pow, Real.sq_sqrt hpos.le]
    rw [he] at hle
    nlinarith only [mul_le_mul_of_nonneg_left hle hμ.le]
  obtain ⟨B,hb,hm,ht,hd⟩ := comparison disk_support c.nonneg c.cap
    c.imass c.igain c.iloc c.irhs (cost_bound c.good c.forcing) (stokes_limit c.cutoffs disk_support)
  have hm' : c.Mx^2 = c.M^2 + B := by rw [c.MXdef,c.Mdef]; exact hm
  have ht' : c.My ≤ c.Ty := by nlinarith [restored_energy hμ c.fields,c.hty]
  have hs : Real.sqrt c.D ≤ 2*Real.sqrt B + c.s := by
    have hh : Real.sqrt (localized c.m c.P c.Q) ≤ 2*Real.sqrt B := by
      have h1 := Real.sqrt_le_sqrt hd
      rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4), show Real.sqrt 4 = 2 by
        nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 4), Real.sqrt_nonneg 4]] at h1
      exact h1
    exact c.wave.wave₅.trans (add_le_add hh le_rfl)
  exact (interior_estimate hμ (Real.sqrt_pos.mpr hpos) (norm_nonneg _) hwi
    c.base c.scale c.changeVar hcap hb c.hm c.ht c.hmx c.htx
    c.wave.wave₁ c.wave.wave₂ hm' ht c.wave.wave₃ c.wave.wave₄ ht' hs).1

/-- Combined conclusion. The last hypothesis, existence of the disk
comparison data, is explicit and has no axiom or proof placeholder. -/
theorem boundary_layers {Ω : Set ℂ} {u : ℂ → ℝ} {μ : ℝ}
    (ho : IsOpen Ω) (ha : volume Ω ≠ ⊤) (hu : ContDiffOn ℝ 1 u Ω)
    (hμ : 0 < μ) (hpos : 0 < ∫ x in Ω, (u x)^2)
    (he : (∫ x in Ω, density u x) = μ * ∫ x in Ω, (u x)^2)
    (data : ∀ p ∈ Ω, Nonempty (ComparisonData Ω u μ p)) :
    (∀ p ∈ Ω, fderiv ℝ u p ≠ 0 ∧ ¬ IsLocalExtr u p) ∧
    (∀ ε > 0, (⨆ x ∈ layer Ω ε, (u x : EReal)) = (⨆ x ∈ Ω, (u x : EReal)) ∧
      (⨅ x ∈ layer Ω ε, (u x : EReal)) = (⨅ x ∈ Ω, (u x : EReal))) := by
  apply hot_spots_from_estimate ho ha hu hμ hpos he
  intro p hp
  obtain ⟨c⟩ := data p hp
  exact ⟨c.h,c.cont,c.maps,estimate ho hu hμ hpos he c⟩


end
end HotSpots.Transfer



/-!
## Removal at the origin for the weighted adjoint solution

The datum hypothesis alone gives local square integrability of both fields.
Scaling a fixed smooth bump gives the cutoffs used with shrinking_cutoff_limit.
-/

namespace HotSpots.Transfer
open Complex MeasureTheory Metric Filter HotSpots.Wirtinger
open scoped ContDiff InnerProductSpace Topology
noncomputable section

/-- The support of compact tests may contain zero. The density behaves
like the reciprocal square radius there, so ordinary area is dominated
on every compact subset by a finite multiple of the weighted measure. -/
theorem weighted_local_memLp {K : Set ℂ} (hK : IsCompact K)
    (hs : K ⊆ {z | normSq z < 1}) {F : ℂ → ℂ} (hf : MemLp F 2 DiskWeak.μ) :
    MemLp F 2 (volume.restrict K) := by
  let w := fun z => ENNReal.ofReal ((1 - normSq z)^2 / normSq z)
  have hw : Measurable w :=
    (((measurable_const.sub continuous_normSq.measurable).pow_const 2).div
      continuous_normSq.measurable).ennreal_ofReal
  have hc : ContinuousOn (fun z : ℂ => normSq z / (1 - normSq z)^2) K :=
    continuous_normSq.continuousOn.div
      ((continuous_const.sub continuous_normSq).pow 2).continuousOn
      (fun z hz => pow_ne_zero _ (sub_ne_zero.mpr (ne_of_gt (hs hz))))
  obtain ⟨C, hb⟩ := hK.exists_bound_of_continuousOn hc
  have hne : ∀ᵐ z : ℂ, z ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using (measure_singleton (μ := (volume : Measure ℂ)) (0 : ℂ))
  have hr : DiskWeak.μ.restrict K = (volume.restrict K).withDensity w := by
    unfold DiskWeak.μ
    rw [Measure.restrict_restrict hK.measurableSet, ← restrict_withDensity hK.measurableSet]
    apply Measure.restrict_congr_set
    apply (ae_withDensity_iff hw).mpr
    filter_upwards [hne] with z hz
    exact fun _ => propext ⟨fun h => h.1, fun h => ⟨h,hz,hs h⟩⟩
  have hdom : volume.restrict K ≤ ENNReal.ofReal C • DiskWeak.μ.restrict K := by
    rw [hr, ← withDensity_smul _ hw]
    refine le_trans (le_of_eq (withDensity_one (μ := volume.restrict K)).symm) ?_
    apply withDensity_mono
    filter_upwards [ae_restrict_mem hK.measurableSet, ae_restrict_of_ae hne] with z hz hn
    change 1 ≤ ENNReal.ofReal C * ENNReal.ofReal ((1 - normSq z)^2 / normSq z)
    have hpos := normSq_pos.mpr hn
    have hd : 0 < 1 - normSq z := sub_pos.mpr (hs hz)
    have hle : normSq z / (1 - normSq z)^2 ≤ C :=
      (le_abs_self _).trans (hb z hz)
    calc
      (1 : ENNReal) = ENNReal.ofReal ((normSq z / (1 - normSq z)^2) *
          ((1 - normSq z)^2 / normSq z)) := by
        rw [div_mul_div_cancel₀ (by positivity), div_self hpos.ne', ENNReal.ofReal_one]
      _ ≤ _ := by
        rw [ENNReal.ofReal_mul (by positivity)]
        exact mul_le_mul_right' (ENNReal.ofReal_le_ofReal hle) _
  exact ((hf.restrict K).smul_measure ENNReal.ofReal_ne_top).mono_measure hdom

/-- The only datum condition needed is the original weighted one. -/
theorem good_local_memLp {K : Set ℂ} (hK : IsCompact K)
    (hs : K ⊆ {z | normSq z < 1}) {g : ℂ → ℂ} (hg : Good g) :
    MemLp g 2 (volume.restrict K) := by
  have hp := weighted_local_memLp hK hs hg
  have hc : ContinuousOn (fun z => (d z)⁻¹) K :=
    (continuous_iff_continuousAt.mpr
      (fun z => (d_differentiable z).continuousAt)).continuousOn.inv₀
        (fun _ hz => d_ne (hs hz))
  obtain ⟨C, hb⟩ := hK.exists_bound_of_continuousOn hc
  have he : (fun z => (d z)⁻¹ * (d z * g z)) =ᵐ[volume.restrict K] g := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    exact inv_mul_cancel_left₀ (d_ne (hs hz)) _
  apply (memLp_congr_ae he).mp
  refine hp.of_le_mul ((hc.aestronglyMeasurable hK.measurableSet).mul hp.1) (c := C) ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hb z hz) (norm_nonneg _)

end
end HotSpots.Transfer

namespace HotSpots.Transfer.Removal
open Complex MeasureTheory Metric Filter HotSpots.Wirtinger
open scoped ContDiff InnerProductSpace Topology
noncomputable section

theorem db_cont {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v) : Continuous (Db v) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ v) := hv.fderiv_right (by simp)
  exact continuous_const.mul ((hd.continuous.clm_apply continuous_const).add
    (continuous_const.mul (hd.continuous.clm_apply continuous_const)))

theorem db_support (v : ℂ → ℂ) : tsupport (Db v) ⊆ tsupport v := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro z hz
  by_contra h
  apply hz
  unfold Db W
  rw [(not_mem_tsupport_iff_eventuallyEq.mp h).fderiv_eq]
  simp

theorem db_compact {v : ℂ → ℂ} (hc : HasCompactSupport v) : HasCompactSupport (Db v) :=
  hc.of_isClosed_subset (isClosed_tsupport _) (db_support _)

def bump : ContDiffBump (0 : ℂ) := ⟨1/2, 1, by norm_num, by norm_num⟩
def ψ (z : ℂ) : ℂ := bump z
def scale (n : ℕ) : ℝ := n + 1
def cap (n : ℕ) (z : ℂ) : ℂ := ψ (scale n • z)
def err (v : ℂ → ℂ) (n : ℕ) (z : ℂ) : ℂ := cap n z * v z

theorem scale_ge_one (n : ℕ) : 1 ≤ scale n := by unfold scale; simp
theorem scale_pos (n : ℕ) : 0 < scale n := lt_of_lt_of_le zero_lt_one (scale_ge_one n)

theorem scale_lim : Tendsto (fun n => (scale n)⁻¹) atTop (𝓝 0) := by
  have ht : Tendsto scale atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right (show (0:ℝ) ≤ 1 from zero_le_one))
      tendsto_natCast_atTop_atTop
  exact ht.inv_tendsto_atTop

theorem psi_smooth : ContDiff ℝ ∞ ψ := ofRealCLM.contDiff.comp bump.contDiff

theorem psi_compact : HasCompactSupport ψ :=
  bump.hasCompactSupport.comp_left (g := Complex.ofReal) Complex.ofReal_zero

theorem cap_smooth (n : ℕ) : ContDiff ℝ ∞ (cap n) :=
  psi_smooth.comp (contDiff_id.const_smul (scale n))

theorem cap_near (n : ℕ) : cap n =ᶠ[𝓝 (0 : ℂ)] (fun _ => 1) := by
  have hc : Continuous (fun z : ℂ => scale n • z) := continuous_id.const_smul _
  have ht : Tendsto (fun z : ℂ => scale n • z) (𝓝 0) (𝓝 0) := by
    simpa only [smul_zero] using (hc.tendsto (0 : ℂ))
  filter_upwards [bump.eventuallyEq_one.comp_tendsto ht] with z hz
  change bump (scale n • z) = 1 at hz
  simp only [cap, ψ, hz, Complex.ofReal_one]

theorem cap_support (n : ℕ) : tsupport (cap n) ⊆ closedBall 0 (scale n)⁻¹ := by
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  by_contra hn
  rw [mem_closedBall, dist_zero_right, ← one_div, not_le] at hn
  have hx : bump.rOut ≤ dist (scale n • z) 0 := by
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (scale_pos n), mul_comm]
    exact ((div_lt_iff₀ (scale_pos n)).mp hn).le
  apply hz
  simp only [cap, ψ, bump.zero_of_le_dist hx, Complex.ofReal_zero]

theorem cap_deriv (n : ℕ) (z : ℂ) :
    Db (cap n) z = (scale n : ℂ) * Db ψ (scale n • z) := by
  have hs : DifferentiableAt ℝ (fun y : ℂ => scale n • id y) z :=
    differentiableAt_id.const_smul _
  have h := fderiv_comp z (psi_smooth.differentiable (by simp) _) hs
  rw [fderiv_const_smul differentiableAt_id, fderiv_id] at h
  unfold Db W
  change fderiv ℝ (cap n) z = _ at h
  rw [h]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, map_smul, id_eq]
  simp only [Complex.real_smul]
  ring

theorem err_smooth {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v) (n : ℕ) :
    ContDiff ℝ ∞ (err v n) := (cap_smooth n).mul hv

theorem err_support (v : ℂ → ℂ) (n : ℕ) : tsupport (err v n) ⊆ tsupport v :=
  tsupport_mul_subset_right

theorem err_ball (v : ℂ → ℂ) (n : ℕ) :
    tsupport (err v n) ⊆ closedBall 0 (scale n)⁻¹ :=
  tsupport_mul_subset_left.trans (cap_support n)

theorem err_compact (v : ℂ → ℂ) (n : ℕ) : HasCompactSupport (err v n) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (err_ball v n)

/-- The test obtained by subtracting the shrinking cap vanishes near zero. -/
theorem cut_test {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v)
    (hs : tsupport v ⊆ {z | normSq z < 1}) (n : ℕ) :
    (fun z => v z - err v n z) ∈ DiskWeak.tests := by
  have hsub : tsupport (fun z => v z - err v n z) ⊆ tsupport v := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro z hz
    by_contra h
    have he : v z = 0 := (not_mem_tsupport_iff_eventuallyEq.mp h).eq_of_nhds
    apply hz
    simp [err,he]
  refine ⟨hv.sub (err_smooth hv n), hc.of_isClosed_subset (isClosed_tsupport _) hsub, ?_⟩
  intro z hz
  refine ⟨?_, hs (hsub hz)⟩
  rintro rfl
  apply (not_mem_tsupport_iff_eventuallyEq.mpr ?_) hz
  filter_upwards [cap_near n] with z he
  simp [err, he]

end
end HotSpots.Transfer.Removal

namespace HotSpots.Transfer.Removal
open Complex MeasureTheory Metric Filter HotSpots.Wirtinger
open scoped ContDiff InnerProductSpace Topology
noncomputable section

theorem joint_bound {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖v z‖ ≤ C ∧ ‖Db v z‖ ≤ C := by
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hv.continuous
  obtain ⟨D,hD⟩ := (db_compact hc).exists_bound_of_continuous (db_cont hv)
  exact ⟨max C D, (norm_nonneg _).trans ((hC 0).trans (le_max_left _ _)),
    fun z => ⟨(hC z).trans (le_max_left _ _), (hD z).trans (le_max_right _ _)⟩⟩

/-- Both error terms have the two-dimensional critical scaling. -/
theorem err_estimates {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) :
    ∃ C : ℝ, ∀ n z, ‖err v n z‖ ≤ C / (scale n)⁻¹ ∧
        ‖-Db (err v n) z‖ ≤ C / (scale n)⁻¹ := by
  obtain ⟨B,hB,hb⟩ := joint_bound psi_smooth psi_compact
  obtain ⟨V,hV,hv'⟩ := joint_bound hv hc
  refine ⟨B*V+B*V,?_⟩
  intro n z
  have h1 : ‖cap n z‖ ≤ B := (hb _).1
  have h2 : ‖Db (cap n) z‖ ≤ scale n * B := by
    rw [cap_deriv, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (scale_pos n)]
    exact mul_le_mul_of_nonneg_left (hb _).2 (scale_pos n).le
  have h3 : B*V ≤ B*V*scale n := le_mul_of_one_le_right (by positivity) (scale_ge_one n)
  have h4 : ‖err v n z‖ ≤ B*V := by
    rw [err,norm_mul]
    exact mul_le_mul h1 (hv' z).1 (norm_nonneg _) hB
  rw [div_eq_mul_inv, inv_inv, add_mul]
  refine ⟨(h4.trans h3).trans (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hB hV)
    (scale_pos n).le)), ?_⟩
  rw [norm_neg]
  have he : Db (err v n) z = Db (cap n) z * v z + cap n z * Db v z :=
    w_mul I ((cap_smooth n).differentiable (by simp) z) (hv.differentiable (by simp) z)
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, mul_comm (B*V), ← mul_assoc]
    exact mul_le_mul h2 (hv' z).1 (norm_nonneg _) (mul_nonneg (scale_pos n).le hB)
  · rw [norm_mul]
    exact (mul_le_mul h1 (hv' z).2 (norm_nonneg _) hB).trans h3

theorem zero_off {f : ℂ → ℂ} {s : Set ℂ} (hs : tsupport f ⊆ s)
    {z : ℂ} (hz : z ∉ s) : f z = 0 :=
  (not_mem_tsupport_iff_eventuallyEq.mp (fun h => hz (hs h))).eq_of_nhds

theorem localized_pair {K : Set ℂ} {A f : ℂ → ℂ}
    (hf : ∀ z ∉ K, f z = 0) (z : ℂ) :
    ⟪K.indicator A z, f z⟫_ℂ = ⟪A z, f z⟫_ℂ := by
  by_cases hz : z ∈ K
  · rw [Set.indicator_of_mem hz]
  · simp [hf z hz]

theorem pair_integrable {K : Set ℂ} {A f : ℂ → ℂ}
    (hK : IsCompact K) (hA : MemLp A 2 (volume.restrict K))
    (hc : Continuous f) (hf : ∀ z ∉ K, f z = 0) :
    Integrable (fun z => ⟪A z, f z⟫_ℂ) := by
  have h1 := (memLp_indicator_iff_restrict hK.measurableSet).mpr hA
  have h2 : MemLp f 2 volume := hc.memLp_of_hasCompactSupport (HasCompactSupport.intro hK hf)
  refine (L2.integrable_inner (𝕜 := ℂ) (h1.toLp _) (h2.toLp _)).congr ?_
  filter_upwards [h1.coeFn_toLp, h2.coeFn_toLp] with z hA' hf'
  rw [hA',hf',localized_pair hf]

theorem pair_limit {K : Set ℂ} {A : ℂ → ℂ} {b : ℕ → ℂ → ℂ}
    (hK : IsCompact K) (hA : MemLp A 2 (volume.restrict K))
    (hb : ∀ n, Continuous (b n)) (hsub : ∀ n z, z ∉ K → b n z = 0)
    (hball : ∀ n z, z ∉ closedBall (0 : ℂ) (scale n)⁻¹ → b n z = 0)
    {C : ℝ} (hc : ∀ n z, ‖b n z‖ ≤ C / (scale n)⁻¹) :
    Tendsto (fun n => ∫ z, ⟪A z, b n z⟫_ℂ) atTop (𝓝 0) := by
  have h1 := (memLp_indicator_iff_restrict hK.measurableSet).mpr hA
  have ht := DiskWeak.shrinking_cutoff_limit (fun n => (scale n)⁻¹)
    (fun n => inv_pos.mpr (scale_pos n)) scale_lim
    (fun n => closedBall (0 : ℂ) (scale n)⁻¹)
    (fun _ => isClosed_closedBall.measurableSet) (fun _ => Set.Subset.rfl)
    h1 hb (fun n z _ => hc n z)
  apply ht.congr'
  refine Eventually.of_forall fun n => ?_
  dsimp only
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact integral_congr_ae (Eventually.of_forall (localized_pair (hsub n)))
  · intro z hz
    simp [hball n z hz]

end
end HotSpots.Transfer.Removal

namespace HotSpots.Transfer
open Complex MeasureTheory Metric Filter HotSpots.Wirtinger Removal
open scoped ContDiff InnerProductSpace Topology
noncomputable section

/-- Passing to the limit in a pairing with tests supported away from zero. -/
theorem pairing_cutoff {K : Set ℂ} {A f : ℂ → ℂ} {b : ℕ → ℂ → ℂ}
    (hK : IsCompact K) (hA : MemLp A 2 (volume.restrict K))
    (hf : Continuous f) (ho : ∀ z ∉ K, f z = 0)
    (hb : ∀ n, Continuous (b n)) (hsub : ∀ n z, z ∉ K → b n z = 0)
    (hball : ∀ n z, z ∉ closedBall (0 : ℂ) (scale n)⁻¹ → b n z = 0)
    {C : ℝ} (hc : ∀ n z, ‖b n z‖ ≤ C / (scale n)⁻¹) :
    Tendsto (fun n => ∫ z, ⟪A z, f z - b n z⟫_ℂ) atTop (𝓝 (∫ z, ⟪A z, f z⟫_ℂ)) := by
  have he : Tendsto
      (fun n => (∫ z, ⟪A z, f z⟫_ℂ) - (∫ z, ⟪A z, b n z⟫_ℂ))
      atTop (𝓝 ((∫ z, ⟪A z, f z⟫_ℂ) - 0)) :=
    tendsto_const_nhds.sub (pair_limit hK hA hb hsub hball hc)
  rw [sub_zero] at he
  apply he.congr'
  refine Eventually.of_forall fun n => ?_
  dsimp only
  rw [← integral_sub (pair_integrable hK hA hf ho) (pair_integrable hK hA (hb n) (hsub n))]
  simp only [inner_sub_right]

/-- Removal for any pair of fields in ordinary local L², applied at the
support of a single test. No regularity of the fields is used. -/
theorem remove_point {A g v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v)
    (hc : HasCompactSupport v) (hs : tsupport v ⊆ {z | normSq z < 1})
    (hA : MemLp A 2 (volume.restrict (tsupport v)))
    (hg : MemLp g 2 (volume.restrict (tsupport v)))
    (h : ∀ w ∈ DiskWeak.tests, (∫ z, ⟪A z, -Db w z⟫_ℂ) = ∫ z, ⟪g z, w z⟫_ℂ) :
    (∫ z, ⟪A z, -Db v z⟫_ℂ) = ∫ z, ⟪g z, v z⟫_ℂ := by
  obtain ⟨C,hC⟩ := err_estimates hv hc
  have hl := pairing_cutoff (f := fun z => -Db v z) (b := fun n z => -Db (err v n) z)
    hc hA (db_cont hv).neg
    (fun _ hz => neg_eq_zero.mpr (zero_off (db_support v) hz))
    (fun n => (db_cont (err_smooth hv n)).neg)
    (fun n _ hz => neg_eq_zero.mpr (zero_off ((db_support _).trans (err_support v n)) hz))
    (fun n _ hz => neg_eq_zero.mpr (zero_off ((db_support _).trans (err_ball v n)) hz))
    (fun n z => (hC n z).2)
  have hr := pairing_cutoff (f := v) (b := err v)
    hc hg hv.continuous (fun _ hz => zero_off Set.Subset.rfl hz)
    (fun n => (err_smooth hv n).continuous) (fun n _ hz => zero_off (err_support v n) hz)
    (fun n _ hz => zero_off (err_ball v n) hz) (fun n z => (hC n z).1)
  refine tendsto_nhds_unique (hl.congr' ?_) hr
  refine Eventually.of_forall fun n => ?_
  dsimp only
  refine Eq.trans ?_ (h _ (cut_test hv hc hs n))
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  have hdiff : Db (fun y => v y - err v n y) z = Db v z - Db (err v n) z :=
    w_sub I (hv.differentiable (by simp) z) ((err_smooth hv n).differentiable (by simp) z)
  dsimp only
  rw [hdiff, neg_sub, sub_neg_eq_add, add_comm, sub_eq_add_neg]

/-- The weighted adjoint solution satisfies the ordinary area identity
on the full unit disk, including tests that do not vanish at zero. -/
theorem solution_weak_full (g : ℂ → ℂ) (hg : Good g) (v : ℂ → ℂ)
    (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v)
    (hs : tsupport v ⊆ {z | normSq z < 1}) :
    (∫ z, ⟪solution g hg z, -Db v z⟫_ℂ) = ∫ z, ⟪g z, v z⟫_ℂ := by
  exact remove_point hv hc hs (weighted_local_memLp hc hs (Lp.memLp (solution g hg)))
    (good_local_memLp hc hs hg) (fun w hw => solution_weak g hg w hw.1 hw.2.1 hw.2.2)

end
end HotSpots.Transfer



namespace HotSpots.Transfer
open Complex MeasureTheory Metric Filter HotSpots.Wirtinger Removal
open scoped ContDiff InnerProductSpace Topology ComplexConjugate
noncomputable section

theorem weighted_energy_integrable {A : ℂ → ℂ} (hA : MemLp A 2 DiskWeak.μ) :
    Integrable (DiskWeak.disk.indicator
      (fun z => (1 - normSq z)^2 / normSq z * ‖A z‖^2)) volume := by
  have hm : MeasurableSet DiskWeak.disk := (measurableSet_singleton (0 : ℂ)).compl.inter
    (measurableSet_lt continuous_normSq.measurable measurable_const)
  have hn : Measurable (fun z => ENNReal.ofReal ((1 - normSq z)^2 / normSq z)) :=
    (((measurable_const.sub continuous_normSq.measurable).pow_const 2).div
      continuous_normSq.measurable).ennreal_ofReal
  have h := (memLp_two_iff_integrable_sq_norm hA.1).mp hA
  unfold DiskWeak.μ at h
  rw [restrict_withDensity hm,
      integrable_withDensity_iff_integrable_smul' hn
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h
  rw [integrable_indicator_iff hm]
  simpa only [ENNReal.toReal_ofReal (div_nonneg (sq_nonneg _) (normSq_nonneg _)), smul_eq_mul]
    using h

theorem mass_tends_to_zero {f : ℂ → ℝ} (hf : Integrable f volume) :
    Tendsto (fun n => ∫ z in closedBall (0 : ℂ) (scale n)⁻¹, f z) atTop (𝓝 0) := by
  let s := fun n => closedBall (0 : ℂ) (scale n)⁻¹
  have hm : ∀ n, MeasurableSet (s n) := fun _ => isClosed_closedBall.measurableSet
  have hne : ∀ᵐ z : ℂ, z ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using (measure_singleton (μ := (volume : Measure ℂ)) (0 : ℂ))
  have hh : Tendsto (fun n => ∫ z, (s n).indicator f z) atTop
      (𝓝 (∫ _z : ℂ, (0 : ℝ))) := by
    apply tendsto_integral_of_dominated_convergence (fun z => ‖f z‖)
      (fun n => (hf.indicator (hm n)).1) hf.norm
    · intro n
      refine Eventually.of_forall fun z => ?_
      by_cases hz : z ∈ s n <;> simp [hz]
    · filter_upwards [hne] with z hz
      apply tendsto_const_nhds.congr'
      filter_upwards [scale_lim.eventually (gt_mem_nhds (dist_pos.mpr hz))] with n hn
      have h : z ∉ s n := fun h => (not_le.mpr hn) (mem_closedBall.mp h)
      simp [h]
  simpa only [integral_indicator (hm _), integral_zero] using hh

/-- At the critical inverse-square singularity, every sufficiently small
disk would carry a fixed positive mass if the value were nonzero. -/
theorem weighted_zero {A : ℂ → ℂ} (hA : MemLp A 2 DiskWeak.μ)
    (hc : ContinuousAt A 0) : A 0 = 0 := by
  by_contra hne
  let f := DiskWeak.disk.indicator (fun z => (1 - normSq z)^2 / normSq z * ‖A z‖^2)
  let u := fun z => (1 - normSq z)^2 * ‖A z‖^2
  have hi : Integrable f volume := weighted_energy_integrable hA
  have hu : ContinuousAt u 0 :=
    ((continuousAt_const.sub continuous_normSq.continuousAt).pow 2).mul (hc.norm.pow 2)
  have hu0 : 0 < u 0 := by
    simpa [u] using (sq_pos_of_pos (norm_pos_iff.mpr hne))
  obtain ⟨c,hc0,hcu⟩ := exists_between hu0
  have hn : ∀ᶠ z in 𝓝 (0 : ℂ), c < u z ∧ normSq z < 1 :=
    (hu.tendsto.eventually (lt_mem_nhds hcu)).and
      ((continuous_normSq.tendsto 0).eventually (gt_mem_nhds (by simp)))
  obtain ⟨δ,hδ,hsmall⟩ := Metric.eventually_nhds_iff.mp hn
  have hvol : 0 < volume.real (closedBall (0 : ℂ) 1) :=
    ENNReal.toReal_pos (measure_closedBall_pos volume _ zero_lt_one).ne'
      measure_closedBall_lt_top.ne
  apply (not_le.mpr (mul_pos hvol hc0))
  apply ge_of_tendsto (mass_tends_to_zero hi)
  filter_upwards [scale_lim.eventually (gt_mem_nhds hδ)] with n hn'
  let r := (scale n)⁻¹
  have hr : 0 < r := inv_pos.mpr (scale_pos n)
  have hnz : ∀ᵐ z : ℂ, z ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using (measure_singleton (μ := (volume : Measure ℂ)) (0 : ℂ))
  calc
    volume.real (closedBall (0 : ℂ) 1) * c =
        ∫ _z in closedBall (0 : ℂ) r, c / r^2 := by
      rw [setIntegral_const, smul_eq_mul, Measure.addHaar_real_closedBall' _ _ hr.le,
        Complex.finrank_real_complex]
      field_simp
      ring
    _ ≤ ∫ z in closedBall (0 : ℂ) r, f z := by
      apply integral_mono_ae (integrableOn_const.mpr (Or.inr measure_closedBall_lt_top)) hi.restrict
      filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet,
        ae_restrict_of_ae hnz] with z hz hz0
      obtain ⟨h1,h2⟩ := hsmall (lt_of_le_of_lt (mem_closedBall.mp hz) hn')
      have hz' : normSq z ≤ r^2 := by
        rw [normSq_eq_norm_sq]
        exact pow_le_pow_left₀ (norm_nonneg _) (by simpa using (mem_closedBall.mp hz)) 2
      change c / r^2 ≤ f z
      unfold f
      rw [Set.indicator_of_mem (show z ∈ DiskWeak.disk from ⟨hz0,h2⟩), div_mul_eq_mul_div]
      exact (div_le_div_of_nonneg_left hc0.le (normSq_pos.mpr hz0) hz').trans
        (div_le_div_of_nonneg_right h1.le (normSq_nonneg _))

/-- The point value refers to a continuous representative of the selected
L² class. No point value is imposed on an arbitrary measurable representative. -/
theorem solution_continuous_zero {g A : ℂ → ℂ} (hg : Good g)
    (he : A =ᵐ[DiskWeak.μ] solution g hg) (hc : ContinuousAt A 0) : A 0 = 0 :=
  weighted_zero ((memLp_congr_ae he).mpr (Lp.memLp _)) hc

end
end HotSpots.Transfer

namespace HotSpots.Transfer
open Complex MeasureTheory Metric Filter HotSpots.Wirtinger Removal
open scoped ContDiff InnerProductSpace Topology ComplexConjugate
noncomputable section

/-- The single missing point and the strictly positive density on the
punctured disk leave the notion of almost everywhere unchanged. -/
theorem weighted_ae_iff {P : ℂ → Prop} : (∀ᵐ z ∂DiskWeak.μ, P z) ↔ ∀ᵐ z ∂area, P z := by
  have hm : MeasurableSet DiskWeak.disk := (measurableSet_singleton (0 : ℂ)).compl.inter
    (measurableSet_lt continuous_normSq.measurable measurable_const)
  have ha : MeasurableSet {z : ℂ | normSq z < 1} :=
    measurableSet_lt continuous_normSq.measurable measurable_const
  have hn : Measurable (fun z => ENNReal.ofReal ((1 - normSq z)^2 / normSq z)) :=
    (((measurable_const.sub continuous_normSq.measurable).pow_const 2).div
      continuous_normSq.measurable).ennreal_ofReal
  have hnz : ∀ᵐ z : ℂ, z ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using (measure_singleton (μ := (volume : Measure ℂ)) (0 : ℂ))
  unfold DiskWeak.μ area
  rw [ae_restrict_iff' hm, ae_withDensity_iff hn, ae_restrict_iff' ha]
  constructor
  · intro h
    filter_upwards [h, hnz] with z hz hz0
    intro hu
    have hx : 0 < 1 - normSq z := sub_pos.mpr hu
    exact hz (ENNReal.ofReal_pos.mpr
      (div_pos (sq_pos_of_pos hx) (normSq_pos.mpr hz0))).ne' ⟨hz0,hu⟩
  · intro h
    filter_upwards [h] with z hz
    exact fun _ hu => hz hu.2

theorem representative_zero {g A : ℂ → ℂ} (hg : Good g)
    (he : A =ᵐ[area] solution g hg) (hc : ContinuousAt A 0) : A 0 = 0 :=
  solution_continuous_zero hg (weighted_ae_iff.mpr he) hc

theorem db_smooth {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (Db v) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ v) := hv.fderiv_right (by simp)
  exact contDiff_const.mul ((hd.clm_apply contDiff_const).add
    (contDiff_const.mul (hd.clm_apply contDiff_const)))

/-- The ordinary bilinear distributional pairing writes the derivative as
∫ A ∂v = -∫ g v, with no conjugation in either integrand. -/
theorem representative_weak {g A : ℂ → ℂ} (hg : Good g) (he : A =ᵐ[area] solution g hg)
    {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v)
    (hs : tsupport v ⊆ {z | normSq z < 1}) :
    (∫ z, D v z * A z) = -(∫ z, v z * g z) := by
  have hs' : tsupport (fun z => conj (v z)) ⊆ tsupport v := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro z hz
    by_contra h
    apply hz
    simp [zero_off (f := v) Set.Subset.rfl h]
  have hw := solution_weak_full g hg (fun z => conj (v z)) (conjCLE.contDiff.comp hv)
    (hc.of_isClosed_subset (isClosed_tsupport _) hs') (hs'.trans hs)
  have hh := congrArg (starRingEnd ℂ) hw
  have hdb (z : ℂ) : Db (fun z => conj (v z)) z = conj (D v z) :=
    DiskWeak.Db_conj_fun (hv.differentiable (by simp) z)
  rw [← integral_conj, ← integral_conj] at hh
  simp only [RCLike.inner_apply, hdb, map_mul, map_neg, starRingEnd_self_apply, neg_mul,
    integral_neg] at hh
  refine Eq.trans ?_ (neg_eq_iff_eq_neg.mp hh)
  have ha : MeasurableSet {z : ℂ | normSq z < 1} :=
    measurableSet_lt continuous_normSq.measurable measurable_const
  apply integral_congr_ae
  filter_upwards [(ae_restrict_iff' ha).mp he] with z hz
  by_cases hu : normSq z < 1
  · rw [hz hu]
  · have h : z ∉ tsupport v := fun h => hu (hs h)
    unfold D W
    rw [(not_mem_tsupport_iff_eventuallyEq.mp h).fderiv_eq]
    simp

/-- Cartesian trace of the real Hessian in the directions 1 and i. -/
def planeLaplacian (v : ℂ → ℂ) (z : ℂ) : ℂ :=
  fderiv ℝ (fderiv ℝ v) z 1 1 + fderiv ℝ (fderiv ℝ v) z I I

theorem laplacian_factor {v : ℂ → ℂ} {z : ℂ} (h : ContDiffAt ℝ 2 v z) :
    planeLaplacian v z = 4 * D (Db v) z := by
  have hm := (h.isSymmSndFDerivAt (by simp)).eq (1 : ℂ) I
  change _ = 4 * ((2 : ℂ)⁻¹ * (fderiv ℝ (W I v) z 1 + -I * fderiv ℝ (W I v) z I))
  rw [w_deriv _ _ h, w_deriv _ _ h, hm]
  unfold planeLaplacian
  linear_combination (fderiv ℝ (fderiv ℝ v) z I I) * Complex.I_sq

/-- The whole disk distributional equation ΔA = 4 ∂̄g. -/
theorem representative_laplacian {g A : ℂ → ℂ} (hg : Good g)
    (he : A =ᵐ[area] solution g hg)
    {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v)
    (hs : tsupport v ⊆ {z | normSq z < 1}) :
    (∫ z, planeLaplacian v z * A z) = -4 * ∫ z, Db v z * g z := by
  have h := representative_weak hg he (db_smooth hv) (db_compact hc) ((db_support v).trans hs)
  have hf (z : ℂ) : planeLaplacian v z = 4 * D (Db v) z :=
    laplacian_factor ((hv.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))).contDiffAt)
  simp only [hf, mul_assoc, integral_const_mul, h, mul_neg, neg_mul]

end
end HotSpots.Transfer



/-!
## The Dirichlet inequality from the mean-zero bound

Compact tests give the weak integration by parts formula. The two real
plane waves together have zero shifted energy. Centering against a
hypothetical strict Dirichlet counterexample contradicts that equality.
-/

namespace HotSpots.Flux.Plane
open MeasureTheory Complex Filter
open scoped InnerProductSpace RealInnerProductSpace ContDiff Topology
noncomputable section

variable {Ω : Set ℂ}

theorem real_coordinates (a b c d : ℝ) :
    ⟪(a : ℂ) + I * b, (c : ℂ) + I * d⟫_ℝ = a*c + b*d := by
  rw [Complex.inner]
  simp
  ring

theorem real_scalar_inner (a b : ℝ) : ⟪a,b⟫_ℝ = a*b := by
  rw [RCLike.inner_apply]
  simp [mul_comm]

theorem test_support_zero {f : ℂ → ℝ} (hf : Test Ω 1 f) {z : ℂ} (hz : z ∉ Ω) :
    f z = 0 ∧ ∀ v, dir f v z = 0 := by
  have h := not_mem_tsupport_iff_eventuallyEq.mp (fun h => hz (hf.2.2 h))
  refine ⟨h.eq_of_nhds,?_⟩
  intro v
  unfold dir
  rw [h.fderiv_eq]
  simp

/-- No boundary regularity is needed because the test vanishes on an
open neighborhood of every point outside the domain. -/
theorem boundary_free_ibp {f g : ℂ → ℝ} (hf : Test Ω 1 f) (hg : ContDiff ℝ 1 g)
    (v : ℂ) :
    (∫ z in Ω, dir f v z * g z) = -∫ z in Ω, f z * dir g v z := by
  have hf' : Continuous (dir f v) :=
    (hf.1.continuous_fderiv le_rfl).clm_apply continuous_const
  have hg' : Continuous (dir g v) :=
    (hg.continuous_fderiv le_rfl).clm_apply continuous_const
  have hi : Integrable (fun z => dir f v z * g z) volume :=
    (hf'.mul hg.continuous).integrable_of_hasCompactSupport
      (hf.2.1.fderiv_apply ℝ v).mul_right
  have hj : Integrable (fun z => f z * dir g v z) volume :=
    (hf.1.continuous.mul hg').integrable_of_hasCompactSupport hf.2.1.mul_right
  have hk : Integrable (fun z => f z * g z) volume :=
    (hf.1.continuous.mul hg.continuous).integrable_of_hasCompactSupport hf.2.1.mul_right
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := f) (g := g) (v := v) hi hj hk
    (hf.1.differentiable le_rfl) (hg.differentiable le_rfl)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω)
    (f := fun z => dir f v z * g z) (fun z hz => by dsimp only; rw [(test_support_zero hf hz).2,zero_mul])]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω)
    (f := fun z => f z * dir g v z) (fun z hz => by dsimp only; rw [(test_support_zero hf hz).1,zero_mul])]
  exact neg_eq_iff_eq_neg.mp he.symm

/-- Classical gradients in L² satisfy the full graph test identity. -/
theorem smooth_full_graph {q : Pair (volume.restrict Ω)} {f : ℂ → ℝ}
    (hf : ContDiff ℝ 1 f)
    (h1 : ∀ᵐ z ∂volume.restrict Ω, q.1 z = f z)
    (h2 : ∀ᵐ z ∂volume.restrict Ω, q.2 z = (dir f 1 z : ℂ) + I * (dir f I z : ℂ)) :
    q ∈ fullGraph Ω (volume.restrict Ω) := by
  intro p hp
  obtain ⟨a,b,ha,hb,hdiv,hvec⟩ := hp
  have hi {u : ℂ → ℝ} (hu : Test Ω 1 u) (v : ℂ) :
      Integrable (fun z => dir u v z * f z) (volume.restrict Ω) := by
    have hd : Continuous (dir u v) :=
      (hu.1.continuous_fderiv le_rfl).clm_apply continuous_const
    exact ((hd.mul hf.continuous).integrable_of_hasCompactSupport
      (hu.2.1.fderiv_apply ℝ v).mul_right).restrict
  have hj {u : ℂ → ℝ} (hu : Test Ω 1 u) (v : ℂ) :
      Integrable (fun z => u z * dir f v z) (volume.restrict Ω) := by
    have hd : Continuous (dir f v) :=
      (hf.continuous_fderiv le_rfl).clm_apply continuous_const
    exact ((hu.1.continuous.mul hd).integrable_of_hasCompactSupport hu.2.1.mul_right).restrict
  have hleft : ⟪p.1,q.1⟫_ℝ =
      ∫ z in Ω, dir a 1 z * f z + dir b I z * f z := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hdiv, h1] with z hd hq
    rw [real_scalar_inner,hd,hq,add_mul]
  have hright : ⟪p.2,q.2⟫_ℝ =
      ∫ z in Ω, a z * dir f 1 z + b z * dir f I z := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hvec, h2] with z hd hq
    rw [hd,hq,real_coordinates]
  rw [hleft, hright, integral_add (hi ha 1) (hi hb I), integral_add (hj ha 1) (hj hb I),
    boundary_free_ibp ha hf, boundary_free_ibp hb hf]
  ring

/-- This graph inclusion follows by closure of the compact-test identities. -/
theorem zero_in_full {p : Pair (volume.restrict Ω)}
    (hp : p ∈ zeroGraph Ω (volume.restrict Ω)) :
    p ∈ fullGraph Ω (volume.restrict Ω) := by
  let ν := volume.restrict Ω
  have hsub : Submodule.span ℝ (scalarTests Ω ν) ≤ fullGraph Ω ν := by
    apply Submodule.span_le.mpr
    intro q hq
    obtain ⟨f,hf,h1,h2⟩ := hq
    exact smooth_full_graph (hf.1.of_le (by norm_num)) h1 h2
  intro v hv
  let K := {q : Pair ν | ⟪v.1,q.1⟫_ℝ + ⟪v.2,q.2⟫_ℝ = 0}
  have hclosed : IsClosed K :=
    isClosed_eq ((continuous_const.inner continuous_fst).add
      (continuous_const.inner continuous_snd)) continuous_const
  have hs : (Submodule.span ℝ (scalarTests Ω ν) : Set (Pair ν)) ⊆ K :=
    fun _ h => (hsub h) v hv
  apply closure_minimal hs hclosed
  rw [← Submodule.topologicalClosure_coe]
  exact hp

end
end HotSpots.Flux.Plane

namespace HotSpots.Flux.Plane
open MeasureTheory Complex Filter
open scoped InnerProductSpace RealInnerProductSpace ContDiff Topology
noncomputable section

variable {S Y : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- If p violates the Dirichlet inequality, every mode orthogonal to p
for the shifted energy must have strictly positive shifted energy unless
its scalar part vanishes. -/
theorem mode_energy {H : Submodule ℝ (S × Y)} {e : S} {μ t : ℝ}
    (hgap : MeanZeroBound H e μ) (hlt : t < μ)
    {p q : S × Y} (hp : p ∈ H) (hq : q ∈ H)
    (hpbad : ‖p.2‖^2 < t * ‖p.1‖^2)
    (heq : ⟪p.2,q.2⟫_ℝ = t * ⟪p.1,q.1⟫_ℝ) :
    t * ‖q.1‖^2 ≤ ‖q.2‖^2 ∧ (‖q.2‖^2 ≤ t * ‖q.1‖^2 → q.1 = 0) := by
  have hn : ⟪p.1,e⟫_ℝ ≠ 0 := by
    intro hz
    exact (not_le.mpr hpbad) ((mul_le_mul_of_nonneg_right hlt.le (sq_nonneg _)).trans (hgap p hp hz))
  let a : ℝ := ⟪q.1,e⟫_ℝ / ⟪p.1,e⟫_ℝ
  have hc : ⟪q.1 - a • p.1,e⟫_ℝ = 0 := by
    rw [inner_sub_left, real_inner_smul_left, div_mul_cancel₀ _ hn, sub_self]
  have hcent : μ * ‖q.1 - a • p.1‖^2 ≤ ‖q.2 - a • p.2‖^2 :=
    hgap _ (H.sub_mem hq (H.smul_mem a hp)) hc
  have hz : t * ‖q.1 - a • p.1‖^2 ≤ ‖q.2 - a • p.2‖^2 :=
    (mul_le_mul_of_nonneg_right hlt.le (sq_nonneg _)).trans hcent
  rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_right, real_inner_smul_right,
    norm_smul, norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs,
    real_inner_comm p.2 q.2, heq, real_inner_comm p.1 q.1] at hz
  have hr : a^2 * (t * ‖p.1‖^2 - ‖p.2‖^2) ≤ ‖q.2‖^2 - t * ‖q.1‖^2 := by
    linarith only [hz]
  have hpos : 0 < t * ‖p.1‖^2 - ‖p.2‖^2 := sub_pos.mpr hpbad
  refine ⟨sub_nonneg.mp ((mul_nonneg (sq_nonneg a) hpos.le).trans hr), ?_⟩
  intro hb
  have ha : a = 0 := by
    by_contra h
    exact (not_le.mpr (mul_pos (sq_pos_of_ne_zero h) hpos)) (hr.trans (sub_nonpos.mpr hb))
  rw [ha,zero_smul,zero_smul,sub_zero,sub_zero] at hcent
  by_contra hq'
  exact (not_le.mpr (mul_lt_mul_of_pos_right hlt (sq_pos_of_pos (norm_pos_iff.mpr hq'))))
    (hcent.trans hb)

/-- The sine and cosine modes together have zero shifted energy. -/
theorem two_modes {H : Submodule ℝ (S × Y)} {e : S} {μ t : ℝ}
    (hgap : MeanZeroBound H e μ) (hlt : t < μ)
    {p q r : S × Y} (hp : p ∈ H) (hq : q ∈ H) (hr : r ∈ H)
    (h1 : ⟪p.2,q.2⟫_ℝ = t * ⟪p.1,q.1⟫_ℝ)
    (h2 : ⟪p.2,r.2⟫_ℝ = t * ⟪p.1,r.1⟫_ℝ)
    (h3 : ‖q.2‖^2 = t * ‖r.1‖^2) (h4 : ‖r.2‖^2 = t * ‖q.1‖^2)
    (hn : ¬(q.1 = 0 ∧ r.1 = 0)) :
    t * ‖p.1‖^2 ≤ ‖p.2‖^2 := by
  by_contra! h
  obtain ⟨hq1,hq2⟩ := mode_energy hgap hlt hp hq h h1
  obtain ⟨hr1,hr2⟩ := mode_energy hgap hlt hp hr h h2
  exact hn ⟨hq2 (by linarith), hr2 (by linarith)⟩

end
end HotSpots.Flux.Plane

namespace HotSpots.Flux.Plane
open MeasureTheory Complex Filter
open scoped InnerProductSpace RealInnerProductSpace ContDiff Topology
noncomputable section

variable {Ω : Set ℂ}

/-- An ordinary plane wave f with horizontal derivative k g.
The companion g has horizontal derivative -k f. -/
structure HorizontalMode (Ω : Set ℂ) (k : ℝ) (f g : ℂ → ℝ)
    (q : Pair (volume.restrict Ω)) : Prop where
  full : q ∈ fullGraph Ω (volume.restrict Ω)
  val : ∀ᵐ z ∂volume.restrict Ω, q.1 z = f z
  grad : ∀ᵐ z ∂volume.restrict Ω, q.2 z = ((k * g z : ℝ) : ℂ)
  cross : ∀ p ∈ zeroGraph Ω (volume.restrict Ω),
    ⟪p.2,q.2⟫_ℝ = k^2 * ⟪p.1,q.1⟫_ℝ

theorem cross_closure {ν : Measure ℂ} {q : Pair ν} {t : ℝ}
    (h : ∀ p ∈ scalarTests Ω ν, ⟪p.2,q.2⟫_ℝ = t * ⟪p.1,q.1⟫_ℝ) :
    ∀ p ∈ zeroGraph Ω ν, ⟪p.2,q.2⟫_ℝ = t * ⟪p.1,q.1⟫_ℝ := by
  let A := {p : Pair ν | ⟪p.2,q.2⟫_ℝ = t * ⟪p.1,q.1⟫_ℝ}
  have hA : IsClosed A := isClosed_eq (continuous_snd.inner continuous_const)
    (continuous_const.mul (continuous_fst.inner continuous_const))
  have hs : (Submodule.span ℝ (scalarTests Ω ν) : Set (Pair ν)) ⊆ A := by
    intro p hp
    change ⟪p.2,q.2⟫_ℝ = t * ⟪p.1,q.1⟫_ℝ
    induction hp using Submodule.span_induction with
    | mem a ha => exact h _ ha
    | zero => simp
    | add a b _ _ h₁ h₂ => simp only [Prod.snd_add,Prod.fst_add,inner_add_left,h₁,h₂,mul_add]
    | smul c a _ ha =>
      change ⟪c • a.2,q.2⟫_ℝ = t * ⟪c • a.1,q.1⟫_ℝ
      rw [real_inner_smul_left,real_inner_smul_left,ha]
      ring
  intro p hp
  apply closure_minimal hs hA
  rw [← Submodule.topologicalClosure_coe]
  exact hp

theorem make_mode (ha : volume Ω ≠ ⊤) {f g : ℂ → ℝ} {k : ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hf' : ∀ z, |f z| ≤ 1) (hg' : ∀ z, |g z| ≤ 1)
    (hx : ∀ z, dir f 1 z = k * g z) (hy : ∀ z, dir f I z = 0)
    (hh : ∀ z, dir g 1 z = -k * f z) :
    ∃ q, HorizontalMode Ω k f g q := by
  let ν := volume.restrict Ω
  haveI : IsFiniteMeasure ν :=
    ⟨by unfold ν; rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr ha⟩
  have h1 : MemLp f 2 ν := MemLp.of_bound hf.continuous.aestronglyMeasurable 1
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hf' z)
  let F := fun z => ((k * g z : ℝ) : ℂ)
  have hF : Continuous F := continuous_ofReal.comp (continuous_const.mul hg.continuous)
  have h2 : MemLp F 2 ν := by
    apply MemLp.of_bound hF.aestronglyMeasurable |k|
    refine Eventually.of_forall fun z => ?_
    rw [show F z = ((k * g z : ℝ) : ℂ) from rfl, norm_real, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hg' z)
  let q : Pair ν := (h1.toLp f, h2.toLp F)
  have hq1 : ∀ᵐ z ∂ν, q.1 z = f z := h1.coeFn_toLp
  have hq2 : ∀ᵐ z ∂ν, q.2 z = F z := h2.coeFn_toLp
  refine ⟨q,?_,hq1,hq2,?_⟩
  · apply smooth_full_graph hf hq1
    filter_upwards [hq2] with z hz
    simp [hz,F,hx,hy]
  apply cross_closure
  intro p hp
  obtain ⟨u,hu,hu1,hu2⟩ := hp
  have htest : Test Ω 1 u := ⟨hu.1.of_le (by norm_num),hu.2⟩
  have hs : ⟪p.1,q.1⟫_ℝ = ∫ z in Ω, u z * f z := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hu1,hq1] with z h hz
    rw [h,hz,real_scalar_inner]
  have hd : ⟪p.2,q.2⟫_ℝ = k * ∫ z in Ω, dir u 1 z * g z := by
    rw [L2.inner_def, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hu2,hq2] with z h hz
    rw [h,hz,Complex.inner]
    simp [F]
    ring
  have he : (∫ z in Ω, u z * dir g 1 z) = -k * ∫ z in Ω, u z * f z := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    refine Eventually.of_forall fun z => ?_
    dsimp only
    rw [hh]
    ring
  rw [hd,hs,boundary_free_ibp htest hg, he]
  ring

theorem mode_mass {ν : Measure ℂ} {k : ℝ} {g : ℂ → ℝ} {u : Scalar ν} {w : Field ν}
    (hu : ∀ᵐ z ∂ν, u z = g z)
    (hw : ∀ᵐ z ∂ν, w z = ((k * g z : ℝ) : ℂ)) :
    ‖w‖^2 = k^2 * ‖u‖^2 := by
  rw [← l2_energy, ← l2_energy, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hu,hw] with z h1 h2
  rw [h1,h2,norm_real,norm_mul,mul_pow,Real.norm_eq_abs,sq_abs]

end
end HotSpots.Flux.Plane

namespace HotSpots.Flux.Plane
open MeasureTheory Complex Filter
open scoped InnerProductSpace RealInnerProductSpace ContDiff Topology
noncomputable section

variable {Ω : Set ℂ}

/-- Plane waves with the same frequency and a quarter-period phase shift. -/
theorem sine_cosine_modes (ha : volume Ω ≠ ⊤) (k : ℝ) :
    ∃ q r, HorizontalMode Ω k (fun z => Real.sin (k*z.re)) (fun z => Real.cos (k*z.re)) q ∧
      HorizontalMode Ω (-k) (fun z => Real.cos (k*z.re)) (fun z => Real.sin (k*z.re)) r := by
  let f := fun z : ℂ => Real.sin (k*z.re)
  let g := fun z : ℂ => Real.cos (k*z.re)
  have hd : ContDiff ℝ 1 (fun z : ℂ => k*z.re) := contDiff_const.mul reCLM.contDiff
  have hf : ContDiff ℝ 1 f := hd.sin
  have hg : ContDiff ℝ 1 g := hd.cos
  have hfx (v z : ℂ) : dir f v z = g z * (k * v.re) := by
    have h : HasFDerivAt f (g z • k • reCLM) z := (reCLM.hasFDerivAt.const_mul k).sin
    rw [dir,h.fderiv]
    rfl
  have hgx (v z : ℂ) : dir g v z = -f z * (k * v.re) := by
    have h : HasFDerivAt g (-f z • k • reCLM) z := (reCLM.hasFDerivAt.const_mul k).cos
    rw [dir,h.fderiv]
    rfl
  have h1 (z : ℂ) : dir f 1 z = k * g z := by rw [hfx,one_re,mul_one,mul_comm]
  have h2 (z : ℂ) : dir g 1 z = -k * f z := by rw [hgx,one_re,mul_one]; ring
  obtain ⟨q,hq⟩ := make_mode ha hf hg (fun _ => Real.abs_sin_le_one _)
    (fun _ => Real.abs_cos_le_one _) h1 (fun z => by simp [hfx]) h2
  obtain ⟨r,hr⟩ := make_mode ha hg hf (fun _ => Real.abs_cos_le_one _)
    (fun _ => Real.abs_sin_le_one _) h2 (fun z => by simp [hgx]) (fun z => by rw [neg_neg,h1])
  exact ⟨q,r,hq,hr⟩

theorem modes_nonzero {ν : Measure ℂ} {e u v : Scalar ν} (he : e ≠ 0)
    {k : ℝ} (hu : ∀ᵐ z ∂ν, u z = Real.sin (k*z.re))
    (hv : ∀ᵐ z ∂ν, v z = Real.cos (k*z.re)) : ¬(u = 0 ∧ v = 0) := by
  rintro ⟨rfl,rfl⟩
  apply he
  apply Lp.ext
  filter_upwards [hu,hv,Lp.coeFn_zero ℝ 2 ν] with z h1 h2 hz
  have h := Real.sin_sq_add_cos_sq (k*z.re)
  rw [← h1,← h2,hz] at h
  norm_num at h

/-- The zero-boundary Poincaré inequality follows from the mean-zero gap
on the full graph. Finite area ensures both trial waves belong to L².
No boundary hypothesis or spectral attainment is required. -/
theorem dirichlet_from_gap (ha : volume Ω ≠ ⊤) {e : Scalar (volume.restrict Ω)} {μ : ℝ}
    (he : e ≠ 0) (hgap : MeanZeroBound (fullGraph Ω (volume.restrict Ω)) e μ) :
    ∀ p ∈ zeroGraph Ω (volume.restrict Ω), μ * ‖p.1‖^2 ≤ ‖p.2‖^2 := by
  intro p hp
  by_contra! h
  have hpos : 0 < ‖p.1‖^2 := by
    by_contra! hn
    have hz := le_antisymm hn (sq_nonneg _)
    rw [hz,mul_zero] at h
    exact (not_lt.mpr (sq_nonneg _)) h
  obtain ⟨t,ht,hμ⟩ := exists_between ((div_lt_iff₀ hpos).mpr h)
  have ht0 : 0 < t := lt_of_le_of_lt (div_nonneg (sq_nonneg _) hpos.le) ht
  let k := Real.sqrt t
  have hk : k^2 = t := Real.sq_sqrt ht0.le
  have hkn : (-k)^2 = t := by rw [neg_sq,hk]
  obtain ⟨q,r,hq,hr⟩ := sine_cosine_modes ha k
  have h1 := hq.cross p hp
  have h2 := hr.cross p hp
  have h3 := mode_mass hr.val hq.grad
  have h4 := mode_mass hq.val hr.grad
  rw [hk] at h1 h3
  rw [hkn] at h2 h4
  have hbound := two_modes hgap hμ (zero_in_full hp) hq.full hr.full h1 h2 h3 h4
    (modes_nonzero he hq.val hr.val)
  exact (not_le.mpr ((div_lt_iff₀ hpos).mp ht)) hbound

end
end HotSpots.Flux.Plane



namespace HotSpots.Wave3
open MeasureTheory Complex HotSpots.Transfer HotSpots.Wave HotSpots.Split
open scoped ENNReal ComplexConjugate
noncomputable section

theorem disk_set : {z : ℂ | normSq z < 1} = Metric.ball (0:ℂ) 1 := by
  ext z
  simp only [Set.mem_setOf_eq, Metric.mem_ball, dist_zero_right, normSq_eq_norm_sq]
  constructor <;> intro h <;> nlinarith [norm_nonneg z]

theorem disk_norm : {z : ℂ | normSq z < 1} = {z : ℂ | ‖z‖ < 1} := by
  rw [disk_set]
  ext z
  simp

theorem disk_ae : ∀ᵐ z ∂area, ‖z‖ < 1 := by
  rw [area, disk_norm]
  exact ae_restrict_mem (measurableSet_lt continuous_norm.measurable measurable_const)

theorem disk_real : area.real Set.univ = Real.pi := by
  rw [area, measureReal_restrict_apply_univ, disk_set, Measure.real_def, Complex.volume_ball]
  simp

local instance : IsFiniteMeasure area := by
  constructor
  rw [area, Measure.restrict_apply_univ, disk_set, Complex.volume_ball]
  simp

abbrev Vec := EuclideanSpace ℂ (Fin 2)

def vec (a b : ℂ) : Vec := (WithLp.equiv 2 (Fin 2 → ℂ)).symm ![a,b]

theorem vec_nsq (a b : ℂ) : ‖vec a b‖^2 = normSq a + normSq b := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
  exact congrArg₂ (· + ·) (Complex.sq_norm a) (Complex.sq_norm b)

theorem vec_cont : Continuous (fun p : ℂ × ℂ => vec p.1 p.2) := by
  refine (PiLp.continuous_equiv_symm 2 (fun _ : Fin 2 => ℂ)).comp
    (f := fun p : ℂ × ℂ => ![p.1,p.2]) (continuous_pi fun i => ?_)
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  (b : ℂ → E) (hm : AEStronglyMeasurable b area) (hl : ∀ᵐ z ∂area, ‖b z‖ ≤ 1)

include hm hl in
theorem mul_mem (w : Scalar area) : MemLp (fun z => w z • b z) 2 area := by
  refine (Lp.memLp w).of_le ((Lp.aestronglyMeasurable w).smul hm) ?_
  filter_upwards [hl] with z hz
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) hz

def lift (w : Scalar area) := (mul_mem b hm hl w).toLp (fun z => w z • b z)

theorem lift_ae (w : Scalar area) : ∀ᵐ z ∂area, lift b hm hl w z = w z • b z :=
  (mul_mem b hm hl w).coeFn_toLp

def multiplier : Scalar area →ₗ[ℂ] Lp E 2 area where
  toFun := lift b hm hl
  map_add' w v := by
    apply Lp.ext
    filter_upwards [lift_ae b hm hl (w + v), Lp.coeFn_add w v,
      Lp.coeFn_add (lift b hm hl w) (lift b hm hl v), lift_ae b hm hl w,
      lift_ae b hm hl v] with z h1 h2 h3 h4 h5
    simp only [h1, h2, h3, Pi.add_apply, h4, h5, add_smul]
  map_smul' c w := by
    change lift b hm hl (c • w) = c • lift b hm hl w
    apply Lp.ext
    filter_upwards [lift_ae b hm hl (c • w), Lp.coeFn_smul c w,
      Lp.coeFn_smul c (lift b hm hl w), lift_ae b hm hl w] with z h1 h2 h3 h4
    simp only [h1, h2, h3, Pi.smul_apply, h4, smul_eq_mul, mul_smul]
end

def γ (z : ℂ) := vec z.re z.im
def δ (z : ℂ) := (d z : ℂ)

theorem γ_nsq (z : ℂ) : ‖γ z‖^2 = ‖z‖^2 := by
  rw [γ, vec_nsq, normSq_ofReal, normSq_ofReal, Complex.sq_norm, normSq_apply]

theorem δ_nsq (z : ℂ) : ‖δ z‖^2 = (1 - ‖z‖^2)^2 := by
  rw [δ, Complex.sq_norm, normSq_ofReal, d, Complex.sq_norm, pow_two]

theorem γ_cont : Continuous γ :=
  vec_cont.comp ((continuous_ofReal.comp continuous_re).prodMk
    (continuous_ofReal.comp continuous_im))

theorem δ_cont : Continuous δ := continuous_ofReal.comp (continuous_const.sub continuous_normSq)

theorem γ_le : ∀ᵐ z ∂area, ‖γ z‖ ≤ 1 := by
  filter_upwards [disk_ae] with z hz
  nlinarith [γ_nsq z, norm_nonneg z]

theorem δ_le : ∀ᵐ z ∂area, ‖δ z‖ ≤ 1 := by
  filter_upwards [disk_support] with z hz
  rw [δ, norm_real, Real.norm_eq_abs, d, abs_of_nonneg (sub_nonneg.mpr hz)]
  exact sub_le_self _ (normSq_nonneg z)

def Γ : Scalar area →ₗ[ℂ] Pair area := multiplier γ γ_cont.aestronglyMeasurable γ_le
def Ld : Scalar area →ₗ[ℂ] Scalar area := multiplier δ δ_cont.aestronglyMeasurable δ_le

theorem coord (w : Scalar area) : ∀ᵐ z ∂area, ‖(Γ w) z‖^2 = ‖z‖^2 * ‖w z‖^2 := by
  filter_upwards [lift_ae γ γ_cont.aestronglyMeasurable γ_le w] with z h
  unfold Γ multiplier
  change ‖lift γ γ_cont.aestronglyMeasurable γ_le w z‖^2 = _
  rw [h, norm_smul, mul_pow, γ_nsq, mul_comm]

theorem loc (w : Scalar area) : ∀ᵐ z ∂area, ‖(Ld w) z‖^2 = (1 - ‖z‖^2)^2 * ‖w z‖^2 := by
  filter_upwards [lift_ae δ δ_cont.aestronglyMeasurable δ_le w] with z h
  unfold Ld multiplier
  change ‖lift δ δ_cont.aestronglyMeasurable δ_le w z‖^2 = _
  rw [h, norm_smul, mul_pow, δ_nsq, mul_comm]

def wave (μ : ℝ) (φ : ℂ → ℂ) (p z : ℂ) :=
  Complex.exp (((Real.sqrt μ * (φ z - p).re : ℝ) : ℂ) * I)
def dwave (μ : ℝ) (φ : ℂ → ℂ) (p z : ℂ) :=
  ((Real.sqrt μ : ℂ) / 2) * deriv φ z * I * wave μ φ p z
def dγ := vec (1/2) (-I/2)
def extra (μ : ℝ) (φ : ℂ → ℂ) (p z : ℂ) := wave μ φ p z • dγ

theorem wave_norm (μ : ℝ) (φ : ℂ → ℂ) (p z : ℂ) : ‖wave μ φ p z‖ = 1 :=
  norm_exp_ofReal_mul_I _

theorem extra_nsq (μ : ℝ) (φ : ℂ → ℂ) (p z : ℂ) : ‖extra μ φ p z‖^2 = 1/2 := by
  rw [extra, norm_smul, wave_norm, one_mul, dγ, vec_nsq, normSq_div, normSq_div,
    normSq_neg, normSq_I, normSq_ofNat, map_one]
  norm_num

theorem wave_meas {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ {z | ‖z‖ < 1}) (μ : ℝ) (p : ℂ) :
    AEStronglyMeasurable (wave μ φ p) area := by
  rw [area, disk_norm]
  refine ContinuousOn.aestronglyMeasurable ?_
    (measurableSet_lt continuous_norm.measurable measurable_const)
  exact ((continuous_ofReal.comp_continuousOn
    (continuousOn_const.mul (continuous_re.comp_continuousOn
      (hφ.continuousOn.sub continuousOn_const)))).mul continuousOn_const).cexp

theorem dwave_nsq {μ : ℝ} (hμ : 0 < μ) (φ : ℂ → ℂ) (p z : ℂ) :
    ‖dwave μ φ p z‖^2 = μ / 4 * ‖deriv φ z‖^2 := by
  rw [dwave, norm_mul, norm_mul, norm_mul, wave_norm, norm_I, norm_div,
    norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_one, mul_one,
    mul_pow, div_pow, Real.sq_sqrt hμ.le]
  norm_num

theorem wave_derivative {φ : ℂ → ℂ} {z : ℂ} (hφ : DifferentiableAt ℂ φ z) (μ : ℝ) (p : ℂ) :
    Wirtinger.D (wave μ φ p) z = dwave μ φ p z := by
  have h1 := (hφ.hasDerivAt.hasFDerivAt.restrictScalars ℝ).sub_const p
  have h2 := (reCLM.hasFDerivAt.comp z h1).const_mul (Real.sqrt μ)
  have h3 := ((ofRealCLM.hasFDerivAt.comp z h2).mul_const I).cexp
  unfold Wirtinger.D Wirtinger.W dwave wave
  simp only [Function.comp_def, Complex.ofRealCLM_apply, Complex.reCLM_apply] at h3
  rw [h3.fderiv]
  simp
  conv_rhs => rw [← Complex.re_add_im (deriv φ z)]
  ring

def weight (m : ℂ → ℝ) (z : ℂ) := (Real.sqrt (m z) : ℂ)
def uMass (m : ℂ → ℝ) (P Q : ℂ → ℂ) (z : ℂ) :=
  weight m z * U z (P z) (Q z)
def xMass (m : ℂ → ℝ) (P Q : ℂ → ℂ) (z : ℂ) :=
  weight m z • vec (x₁ z (P z) (Q z)) (x₂ z (P z) (Q z))
def uD (P t : ℂ → ℂ) (z : ℂ) := P z + z * t z
def xD (P t : ℂ → ℂ) (z : ℂ) :=
  vec ((2*z*P z + z^2*t z + t z)/2) ((2*z*P z + z^2*t z - t z)/(2*I))
def vMass (μ : ℝ) (φ : ℂ → ℂ) (p : ℂ) (m : ℂ → ℝ) (z : ℂ) :=
  weight m z * wave μ φ p z

theorem weight_nsq {m : ℂ → ℝ} {z : ℂ} (h : 0 ≤ m z) : ‖weight m z‖^2 = m z := by
  rw [weight, norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt h]

theorem u_nsq {m : ℂ → ℝ} {z : ℂ} (h : 0 ≤ m z) (P Q : ℂ → ℂ) :
    ‖uMass m P Q z‖^2 = m z * normSq (U z (P z) (Q z)) := by
  rw [uMass, norm_mul, mul_pow, weight_nsq h, Complex.sq_norm]

theorem x_nsq {m : ℂ → ℝ} {z : ℂ} (h : 0 ≤ m z) (P Q : ℂ → ℂ) :
    ‖xMass m P Q z‖^2 = m z * (normSq (x₁ z (P z) (Q z)) + normSq (x₂ z (P z) (Q z))) := by
  rw [xMass, norm_smul, mul_pow, weight_nsq h, vec_nsq]

theorem xD_nsq (P t : ℂ → ℂ) (z : ℂ) :
    ‖xD P t z‖^2 = (normSq (2*z*P z + z^2*t z) + normSq (t z))/2 := by
  rw [xD, vec_nsq, Disk.multiplier_average]

theorem v_nsq {m : ℂ → ℝ} {z : ℂ} (h : 0 ≤ m z) (μ : ℝ) (φ : ℂ → ℂ) (p : ℂ) :
    ‖vMass μ φ p m z‖^2 = m z := by
  rw [vMass, norm_mul, wave_norm, mul_one, weight_nsq h]

def fMass (μ : ℝ) (φ : ℂ → ℂ) (p : ℂ) (m : ℂ → ℝ) (P Q : ℂ → ℂ) (c z : ℂ) :=
  uMass m P Q z + c * vMass μ φ p m z
def fD (μ : ℝ) (φ : ℂ → ℂ) (p : ℂ) (P t : ℂ → ℂ) (c z : ℂ) :=
  uD P t z + c * dwave μ φ p z
def yMass (μ : ℝ) (φ : ℂ → ℂ) (p : ℂ) (m : ℂ → ℝ) (P Q : ℂ → ℂ) (c z : ℂ) :=
  xMass m P Q z + c • (vMass μ φ p m z • γ z)
def yD (μ : ℝ) (φ : ℂ → ℂ) (p : ℂ) (P t : ℂ → ℂ) (c z : ℂ) :=
  xD P t z + c • (dwave μ φ p z • γ z + extra μ φ p z)

def diskNorm {E : Type*} [NormedAddCommGroup E] (f : ℂ → E) :=
  Real.sqrt (∫ z, ‖f z‖^2 ∂area)

/-- The remaining scalar identities involve concrete functions, with all
integrals taken against two-dimensional Lebesgue measure on the unit disk. -/
structure Input (μ : ℝ) (φ : ℂ → ℂ) (p : ℂ) (m : ℂ → ℝ) (P Q t : ℂ → ℂ)
    (N My Ty D s : ℝ) where
  c : ℂ
  measurableP : AEStronglyMeasurable P area
  measurableQ : AEStronglyMeasurable Q area
  measurableT : AEStronglyMeasurable t area
  integrableM : Integrable m area
  area_cap : (∫ z, m z ∂area) ≤ Real.pi * (28/33)
  base_mass : N = diskNorm (fMass μ φ p m P Q c)
  base_deriv : N = diskNorm (fD μ φ p P t c)
  restored_mass : My = diskNorm (yMass μ φ p m P Q c)
  restored_deriv : Ty = diskNorm (yD μ φ p P t c)
  weighted : D = ∫ z, d z^2 * ‖fMass μ φ p m P Q c z‖^2 ∂area
  scale : s = 5/3 * ‖c‖

section
variable {E : Type*} [NormedAddCommGroup E]
def Rep (w : Lp E 2 area) (f : ℂ → E) : Prop := ∀ᵐ z ∂area, w z = f z

theorem repLift {f : ℂ → E} (hf : MemLp f 2 area) : Rep (hf.toLp f) f :=
  hf.coeFn_toLp

variable {w v : Lp E 2 area} {f g : ℂ → E}
theorem Rep.add (hw : Rep w f) (hv : Rep v g) : Rep (w+v) (fun z => f z + g z) := by
  filter_upwards [hw, hv, Lp.coeFn_add w v] with z h1 h2 h3
  simp only [h3, Pi.add_apply, h1, h2]

theorem Rep.smul [NormedSpace ℂ E] (hw : Rep w f) (c : ℂ) :
    Rep (c • w) (fun z => c • f z) := by
  filter_upwards [hw, Lp.coeFn_smul c w] with z h1 h2
  simp only [h2, Pi.smul_apply, h1]

theorem Rep.gamma {w : Scalar area} {f : ℂ → ℂ} (hw : Rep w f) :
    Rep (Γ w) (fun z => f z • γ z) := by
  filter_upwards [hw, lift_ae γ γ_cont.aestronglyMeasurable γ_le w] with z h1 h2
  exact h2.trans (by rw [h1])

theorem Rep.nsq [InnerProductSpace ℝ E] (hw : Rep w f) :
    ‖w‖^2 = ∫ z, ‖f z‖^2 ∂area := by
  rw [← Flux.Plane.l2_energy]
  apply integral_congr_ae
  filter_upwards [hw] with z h
  rw [h]

theorem Rep.norm [InnerProductSpace ℝ E] (hw : Rep w f) : ‖w‖ = diskNorm f := by
  rw [diskNorm, ← hw.nsq, Real.sqrt_sq (norm_nonneg _)]

theorem Rep.local_nsq {w : Scalar area} {f : ℂ → ℂ} (hw : Rep w f) :
    ‖Ld w‖^2 = ∫ z, d z^2 * ‖f z‖^2 ∂area := by
  rw [← Flux.Plane.l2_energy]
  apply integral_congr_ae
  filter_upwards [hw, loc w] with z h h'
  rw [h', h, d, Complex.sq_norm z]
end

variable {μ N M T Mx Tx My Ty D s R : ℝ} {φ P Q t : ℂ → ℂ} {p : ℂ} {m : ℂ → ℝ}

theorem weight_meas (hm : Integrable m area) : AEStronglyMeasurable (weight m) area :=
  hm.aestronglyMeasurable.aemeasurable.sqrt.complex_ofReal.aestronglyMeasurable

theorem u_meas (hm : Integrable m area) (hP : AEStronglyMeasurable P area)
    (hQ : AEStronglyMeasurable Q area) : AEStronglyMeasurable (uMass m P Q) area :=
  (weight_meas hm).mul ((continuous_id.aestronglyMeasurable.mul hP).add
    (continuous_conj.aestronglyMeasurable.mul hQ))

theorem x_meas (hm : Integrable m area) (hP : AEStronglyMeasurable P area)
    (hQ : AEStronglyMeasurable Q area) : AEStronglyMeasurable (xMass m P Q) area := by
  have hp := (((continuous_id (X := ℂ)).pow 2).aestronglyMeasurable.mul hP).add hQ
  have hq := hP.add (((continuous_conj.pow 2).aestronglyMeasurable).mul hQ)
  refine (weight_meas hm).smul (vec_cont.comp_aestronglyMeasurable
    (f := fun z => (x₁ z (P z) (Q z), x₂ z (P z) (Q z))) ?_)
  simp only [x₁, x₂, plus, minus, div_eq_mul_inv]
  exact ((hp.add hq).mul_const _).prodMk ((hp.sub hq).mul_const _)

theorem uD_meas (hP : AEStronglyMeasurable P area) (ht : AEStronglyMeasurable t area) :
    AEStronglyMeasurable (uD P t) area :=
  hP.add (continuous_id.aestronglyMeasurable.mul ht)

theorem xD_meas (hP : AEStronglyMeasurable P area) (ht : AEStronglyMeasurable t area) :
    AEStronglyMeasurable (xD P t) area := by
  have hz := continuous_id (X := ℂ)
  have ha := (((hz.aestronglyMeasurable.const_mul (2 : ℂ)).mul hP).add
    ((hz.pow 2).aestronglyMeasurable.mul ht))
  unfold xD
  simp only [div_eq_mul_inv]
  exact vec_cont.comp_aestronglyMeasurable
    (((ha.add ht).mul_const _).prodMk ((ha.sub ht).mul_const _))

theorem lift_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : ℂ → E} (hf : MemLp f 2 area) {g : ℂ → ℝ} (h : ∀ᵐ z ∂area, ‖f z‖^2 = g z) :
    ‖hf.toLp f‖^2 = ∫ z, g z ∂area :=
  (repLift hf).nsq.trans (integral_congr_ae h)

theorem mem_of_energy {E : Type*} [NormedAddCommGroup E] {f : ℂ → E}
    (hf : AEStronglyMeasurable f area) {g : ℂ → ℝ} (hg : Integrable g area)
    (h : ∀ᵐ z ∂area, ‖f z‖^2 = g z) : MemLp f 2 area :=
  (memLp_two_iff_integrable_sq_norm hf).mpr (hg.congr (Filter.EventuallyEq.symm h))

theorem v_mem (hφ : DifferentiableOn ℂ φ {z | ‖z‖ < 1}) (μ : ℝ) (p : ℂ)
    (hm : Integrable m area) (hn : ∀ᵐ z ∂area, 0 ≤ m z) :
    MemLp (vMass μ φ p m) 2 area := by
  refine mem_of_energy ((weight_meas hm).mul (wave_meas hφ μ p)) hm ?_
  filter_upwards [hn] with z h
  exact v_nsq h μ φ p

theorem dv_mem (hμ : 0 < μ) (hφ : DifferentiableOn ℂ φ {z | ‖z‖ < 1}) (p : ℂ)
    (hc : ∀ z : ℂ, ‖z‖ < 1 → m z = μ / 4 * ‖deriv φ z‖^2) (hm : Integrable m area) :
    MemLp (dwave μ φ p) 2 area := by
  refine mem_of_energy ((((aestronglyMeasurable_deriv φ area).const_mul
    ((Real.sqrt μ : ℂ) / 2)).mul_const I).mul (wave_meas hφ μ p)) hm ?_
  filter_upwards [disk_ae] with z hz
  exact (dwave_nsq hμ φ p z).trans (hc z hz).symm

theorem extra_mem (hφ : DifferentiableOn ℂ φ {z | ‖z‖ < 1}) (μ : ℝ) (p : ℂ) :
    MemLp (extra μ φ p) 2 area := by
  refine mem_of_energy ((wave_meas hφ μ p).smul aestronglyMeasurable_const)
    (integrable_const (1/2 : ℝ)) ?_
  exact Filter.Eventually.of_forall (extra_nsq μ φ p)

theorem extra_energy (he : MemLp (extra μ φ p) 2 area) :
    ‖he.toLp _‖^2 = Real.pi / 2 := by
  rw [lift_sq he (g := fun _ => 1/2) (Filter.Eventually.of_forall (extra_nsq μ φ p)),
    integral_const, disk_real, smul_eq_mul]
  ring

theorem x_mem (hm : Integrable m area) (hP : AEStronglyMeasurable P area)
    (hQ : AEStronglyMeasurable Q area) (hn : ∀ᵐ z ∂area, 0 ≤ m z)
    (imass : Integrable (fun z => m z * normSq (U z (P z) (Q z))) area)
    (igain : Integrable (fun z => gain z (P z) (Q z) (m z)) area) :
    MemLp (xMass m P Q) 2 area := by
  refine mem_of_energy (x_meas hm hP hQ) (imass.add igain) ?_
  filter_upwards [hn] with z h
  exact (x_nsq h P Q).trans (pair_mass z (P z) (Q z) (m z))

theorem cutoff_u (cutoffs : DerivativeData P T Tx R) (hP : AEStronglyMeasurable P area)
    (ht : AEStronglyMeasurable cutoffs.t area) : MemLp (uD P cutoffs.t) 2 area :=
  mem_of_energy (uD_meas hP ht) cutoffs.iU
    (Filter.Eventually.of_forall fun z => Complex.sq_norm (uD P cutoffs.t z))

theorem cutoff_x (cutoffs : DerivativeData P T Tx R) (hP : AEStronglyMeasurable P area)
    (ht : AEStronglyMeasurable cutoffs.t area) : MemLp (xD P cutoffs.t) 2 area :=
  mem_of_energy (xD_meas hP ht) (cutoffs.iX.div_const 2)
    (Filter.Eventually.of_forall (xD_nsq P cutoffs.t))

theorem cutoff_u_energy (cutoffs : DerivativeData P T Tx R)
    (hu : MemLp (uD P cutoffs.t) 2 area) : ‖hu.toLp _‖^2 = T^2 := by
  rw [← cutoffs.eU]
  exact lift_sq hu (Filter.Eventually.of_forall fun z => Complex.sq_norm (uD P cutoffs.t z))

theorem cutoff_x_energy (cutoffs : DerivativeData P T Tx R)
    (hx : MemLp (xD P cutoffs.t) 2 area) : ‖hx.toLp _‖^2 = Tx^2 := by
  calc
    _ = ∫ z, (normSq (2*z*P z + z^2*cutoffs.t z) + normSq (cutoffs.t z))/2 ∂area :=
      lift_sq hx (Filter.Eventually.of_forall (xD_nsq P cutoffs.t))
    _ = _ := by rw [integral_div, cutoffs.eX]; ring

theorem localized_eq (hu : MemLp (uMass m P Q) 2 area) (hn : ∀ᵐ z ∂area, 0 ≤ m z) :
    localized m P Q = ‖Ld (hu.toLp _)‖^2 := by
  rw [(repLift hu).local_nsq, localized]
  apply integral_congr_ae
  filter_upwards [hn] with z h
  rw [u_nsq h, mul_assoc]

/-- Canonical construction of the Hilbert-space fields from ordinary disk
functions. In particular neither multiplier nor its universal norm identity
is a field of Input. -/
def Input.toWave (i : Input μ φ p m P Q t N My Ty D s)
    (hμ : 0 < μ) (hφ : DifferentiableOn ℂ φ {z | ‖z‖ < 1})
    (hc : ∀ z : ℂ, ‖z‖ < 1 → m z = μ / 4 * ‖deriv φ z‖^2)
    (cutoffs : DerivativeData P T Tx R) (hn : ∀ᵐ z ∂area, 0 ≤ m z)
    (imass : Integrable (fun z => m z * normSq (U z (P z) (Q z))) area)
    (igain : Integrable (fun z => gain z (P z) (Q z) (m z)) area)
    (Mdef : M^2 = mass m P Q) (MXdef : Mx^2 = pairMass m P Q)
    (hm : 0 ≤ M) (ht : 0 ≤ T) (hmx : 0 ≤ Mx) (htx : 0 ≤ Tx)
    (ht_eq : t = cutoffs.t := by rfl) :
    Wave.Data N M T Mx Tx My Ty D (localized m P Q) s := by
  subst t
  have hu : MemLp (uMass m P Q) 2 area := by
    refine mem_of_energy (u_meas i.integrableM i.measurableP i.measurableQ) imass ?_
    filter_upwards [hn] with z h
    exact u_nsq h P Q
  have hx := x_mem i.integrableM i.measurableP i.measurableQ hn imass igain
  have hdu := cutoff_u cutoffs i.measurableP i.measurableT
  have hdx := cutoff_x cutoffs i.measurableP i.measurableT
  have hv := v_mem hφ μ p i.integrableM hn
  have hdv := dv_mem hμ hφ p hc i.integrableM
  have hk := extra_mem hφ μ p
  have ev : ‖hv.toLp _‖^2 = ∫ z, m z ∂area := by
    apply lift_sq hv
    filter_upwards [hn] with z h
    exact v_nsq h μ φ p
  have edv : ‖hdv.toLp _‖^2 = ∫ z, m z ∂area := by
    apply lift_sq hdv
    filter_upwards [disk_ae] with z hz
    exact (dwave_nsq hμ φ p z).trans (hc z hz).symm
  have ef : Rep (hu.toLp _ + i.c • hv.toLp _) (fMass μ φ p m P Q i.c) :=
    (repLift hu).add ((repLift hv).smul i.c)
  have edf : Rep (hdu.toLp _ + i.c • hdv.toLp _) (fD μ φ p P cutoffs.t i.c) :=
    (repLift hdu).add ((repLift hdv).smul i.c)
  have ey : Rep (hx.toLp _ + i.c • Γ (hv.toLp _)) (yMass μ φ p m P Q i.c) :=
    (repLift hx).add ((repLift hv).gamma.smul i.c)
  have edy : Rep (hdx.toLp _ + i.c • (Γ (hdv.toLp _) + hk.toLp _))
      (yD μ φ p P cutoffs.t i.c) :=
    (repLift hdx).add (((repLift hdv).gamma.add (repLift hk)).smul i.c)
  refine {
    ν := area
    disk := ?_
    F := hu.toLp _ + i.c • hv.toLp _
    V := hv.toLp _
    dF := hdu.toLp _ + i.c • hdv.toLp _
    dV := hdv.toLp _
    c := i.c
    X := hx.toLp _
    dX := hdx.toLp _
    K := hk.toLp _
    Γ := Γ
    Ld := Ld
    coord := coord
    loc := loc
    mass_cap := ev.le.trans i.area_cap
    deriv_id := edv.trans ev.symm
    coord_deriv := extra_energy hk
    base_mass := i.base_mass.trans ef.norm.symm
    base_deriv := i.base_deriv.trans edf.norm.symm
    mass := ?_
    deriv := ?_
    pair_mass := ?_
    pair_deriv := (sq_eq_sq₀ htx (norm_nonneg _)).mp (cutoff_x_energy cutoffs hdx).symm
    restored_mass := i.restored_mass.trans ey.norm.symm
    restored_deriv := i.restored_deriv.trans edy.norm.symm
    weighted := i.weighted.trans ef.local_nsq.symm
    localized := ?_
    scale := i.scale }
  · filter_upwards [disk_support] with z h
    exact (Complex.sq_norm z).le.trans h
  · rw [add_sub_cancel_right]
    apply (sq_eq_sq₀ hm (norm_nonneg _)).mp
    rw [Mdef, mass]
    symm
    apply lift_sq hu
    filter_upwards [hn] with z h
    exact u_nsq h P Q
  · rw [add_sub_cancel_right]
    exact (sq_eq_sq₀ ht (norm_nonneg _)).mp (cutoff_u_energy cutoffs hdu).symm
  · apply (sq_eq_sq₀ hmx (norm_nonneg _)).mp
    rw [MXdef, pairMass]
    symm
    apply lift_sq hx
    filter_upwards [hn] with z h
    exact x_nsq h P Q
  · rw [add_sub_cancel_right]
    exact localized_eq hu hn

end
end HotSpots.Wave3

namespace HotSpots.Wave3
open MeasureTheory Complex HotSpots.Transfer HotSpots.Wave HotSpots.Split
open scoped ENNReal ComplexConjugate Topology
noncomputable section

variable {φ : ℂ → ℂ} {μ : ℝ} {z : ℂ} {m : ℂ → ℝ}

theorem wave_diff (hφ : DifferentiableAt ℂ φ z) (μ : ℝ) (p : ℂ) :
    DifferentiableAt ℝ (wave μ φ p) z := by
  have h1 := (hφ.hasDerivAt.hasFDerivAt.restrictScalars ℝ).sub_const p
  have h2 := (reCLM.hasFDerivAt.comp z h1).const_mul (Real.sqrt μ)
  exact ((ofRealCLM.hasFDerivAt.comp z h2).mul_const I).cexp.differentiableAt

theorem wave_bar_derivative (hφ : DifferentiableAt ℂ φ z) (μ : ℝ) (p : ℂ) :
    Wirtinger.Db (wave μ φ p) z =
      ((Real.sqrt μ : ℂ) / 2) * conj (deriv φ z) * I * wave μ φ p z := by
  have h1 := (hφ.hasDerivAt.hasFDerivAt.restrictScalars ℝ).sub_const p
  have h2 := (reCLM.hasFDerivAt.comp z h1).const_mul (Real.sqrt μ)
  have h3 := ((ofRealCLM.hasFDerivAt.comp z h2).mul_const I).cexp
  unfold Wirtinger.Db Wirtinger.W wave
  simp only [Function.comp_def, Complex.ofRealCLM_apply, Complex.reCLM_apply] at h3
  rw [h3.fderiv]
  simp
  conv_rhs => rw [← Complex.re_add_im (conj (deriv φ z)), conj_re, conj_im, ofReal_neg]
  ring

theorem holomorphic_bar_derivative (hφ : DifferentiableAt ℂ φ z) :
    Wirtinger.Db φ z = 0 := by
  unfold Wirtinger.Db Wirtinger.W
  rw [(hφ.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  simp [← mul_assoc]

/-- Pointwise plane-wave equation with the actual Wirtinger derivatives. -/
theorem wave_pde (hμ : 0 < μ) (hφ : DifferentiableOn ℂ φ {z | ‖z‖ < 1})
    (hc : ∀ y : ℂ, ‖y‖ < 1 → m y = μ / 4 * ‖deriv φ y‖^2)
    (hz : ‖z‖ < 1) (p : ℂ) :
    -Wirtinger.Db (Wirtinger.D (wave μ φ p)) z = (m z : ℂ) * wave μ φ p z := by
  have ho : IsOpen {y : ℂ | ‖y‖ < 1} := isOpen_lt continuous_norm continuous_const
  have h := hφ.differentiableAt (ho.mem_nhds hz)
  have h' := (hφ.deriv ho).differentiableAt (ho.mem_nhds hz)
  have he : Wirtinger.D (wave μ φ p) =ᶠ[𝓝 z] dwave μ φ p := by
    filter_upwards [ho.mem_nhds hz] with x hx
    exact wave_derivative (hφ.differentiableAt (ho.mem_nhds hx)) μ p
  have hDb : Wirtinger.Db (Wirtinger.D (wave μ φ p)) z = Wirtinger.Db (dwave μ φ p) z := by
    unfold Wirtinger.Db Wirtinger.W
    rw [he.fderiv_eq]
  have hcoeff : DifferentiableAt ℂ
      (fun y => ((Real.sqrt μ : ℂ) / 2) * deriv φ y * I) z :=
    ((differentiableAt_const _).mul h').mul (differentiableAt_const _)
  rw [hDb, Wirtinger.Db]
  unfold dwave
  rw [Wirtinger.w_mul I (hcoeff.restrictScalars ℝ) (wave_diff h μ p)]
  have hd := holomorphic_bar_derivative hcoeff
  have hb := wave_bar_derivative h μ p
  unfold Wirtinger.Db at hd hb
  rw [hd, hb, zero_mul, zero_add, hc z hz, Complex.sq_norm]
  have hs : (Real.sqrt μ : ℂ)^2 = μ := by
    rw [← ofReal_pow, Real.sq_sqrt hμ.le]
  calc
    _ = -(I^2) * ((Real.sqrt μ : ℂ)^2 / 4) * (deriv φ z * conj (deriv φ z)) *
      wave μ φ p z := by ring
    _ = _ := by rw [I_sq, hs, mul_conj, ofReal_mul, ofReal_div, ofReal_ofNat]; ring

theorem coord_diff (i : Fin 2) (z : ℂ) : DifferentiableAt ℝ (fun x => γ x i) z := by
  fin_cases i
  · exact (ofRealCLM.hasFDerivAt.comp z reCLM.hasFDerivAt).differentiableAt
  · exact (ofRealCLM.hasFDerivAt.comp z imCLM.hasFDerivAt).differentiableAt

theorem coord_derivative (i : Fin 2) (z : ℂ) :
    Wirtinger.D (fun x => γ x i) z = dγ i := by
  unfold Wirtinger.D Wirtinger.W
  fin_cases i
  · change (2 : ℂ)⁻¹ * (fderiv ℝ (ofRealCLM ∘ reCLM) z 1 +
      -I * fderiv ℝ (ofRealCLM ∘ reCLM) z I) = 1 / 2
    rw [(ofRealCLM.hasFDerivAt.comp z reCLM.hasFDerivAt).fderiv]
    simp
  · change (2 : ℂ)⁻¹ * (fderiv ℝ (ofRealCLM ∘ imCLM) z 1 +
      -I * fderiv ℝ (ofRealCLM ∘ imCLM) z I) = -I / 2
    rw [(ofRealCLM.hasFDerivAt.comp z imCLM.hasFDerivAt).fderiv]
    simp
    ring

theorem correction_derivative (hφ : DifferentiableAt ℂ φ z)
    (μ : ℝ) (p c : ℂ) (i : Fin 2) :
    Wirtinger.D (fun x => c * (wave μ φ p x * γ x i)) z =
      (c • (dwave μ φ p z • γ z + extra μ φ p z)) i := by
  have hw := wave_diff hφ μ p
  have hg := coord_diff i z
  have h1 := wave_derivative hφ μ p
  have h2 := coord_derivative i z
  unfold Wirtinger.D at *
  rw [Wirtinger.w_mul (-I) (differentiableAt_const c) (hw.mul hg),
    Wirtinger.w_const, zero_mul, zero_add, Wirtinger.w_mul (-I) hw hg, h1, h2]
  rfl

end
end HotSpots.Wave3



namespace HotSpots.Gain3
open MeasureTheory Complex HotSpots.Transfer HotSpots.Split
open scoped ComplexConjugate
noncomputable section

theorem q_bound {z : ℂ} (hz : 1/2 < normSq z) (p q : ℂ) :
    normSq q ≤ 4 * normSq (U z p q) + 2 * normSq p := by
  have h : normSq (conj z * q) ≤ 2 * normSq (U z p q) + 2 * normSq (z * p) := by
    have hu : conj z * q = U z p q - z * p := by simp [U]
    rw [hu, normSq_eq_norm_sq, normSq_eq_norm_sq, normSq_eq_norm_sq]
    have h1 := norm_sub_le (U z p q) (z * p)
    have h2 := norm_nonneg (U z p q - z * p)
    nlinarith [sq_nonneg (‖U z p q‖ - ‖z * p‖)]
  rw [normSq_mul, normSq_mul, normSq_conj] at h
  apply le_of_mul_le_mul_left _ (show 0 < normSq z by linarith)
  nlinarith [mul_le_mul_of_nonneg_right hz.le (normSq_nonneg (U z p q))]

theorem gain_bound {z p q : ℂ} {m C : ℝ} (hz : normSq z ≤ 1)
    (hn : 0 ≤ m) (cap : d z^2 * m ≤ 28/33)
    (hq : normSq z ≤ 1/2 → normSq q ≤ C) :
    ‖gain z p q m‖ ≤ |C| + 3 * normSq p + 4 * (m * normSq (U z p q)) := by
  have hp := normSq_nonneg p
  have hu := normSq_nonneg (U z p q)
  have hw := mul_nonneg (sq_nonneg (d z)) hn
  have hw1 : d z^2 * m ≤ 1 := by linarith
  have hwm : d z^2 * m ≤ m := by
    exact mul_le_of_le_one_left hn (by unfold d; nlinarith [normSq_nonneg z])
  have hb : normSq p + normSq q ≤ |C| + 3 * normSq p + 4 * normSq (U z p q) := by
    by_cases h : normSq z ≤ 1/2
    · linarith [hq h, le_abs_self C]
    · linarith [q_bound (lt_of_not_ge h) p q, abs_nonneg C]
  rw [Real.norm_eq_abs, gain, abs_of_nonneg
    (div_nonneg (mul_nonneg hw (add_nonneg hp (normSq_nonneg q))) (by norm_num))]
  have h1 := mul_le_mul_of_nonneg_left hb hw
  have h2 := mul_le_of_le_one_left (show 0 ≤ |C| + 3 * normSq p by positivity) hw1
  have h3 := mul_le_mul_of_nonneg_right hwm hu
  linarith [mul_nonneg hn hu, abs_nonneg C]

variable {m : ℂ → ℝ} {P Q : ℂ → ℂ}

theorem gain_meas (hm : Integrable m area) (hP : AEStronglyMeasurable P area)
    (hQ : AEStronglyMeasurable Q area) :
    AEStronglyMeasurable (fun z => gain z (P z) (Q z) (m z)) area := by
  have hd : Continuous d := continuous_const.sub continuous_normSq
  have hp := continuous_normSq.comp_aestronglyMeasurable hP
  have hq := continuous_normSq.comp_aestronglyMeasurable hQ
  simp only [gain, div_eq_mul_inv]
  exact (((hd.pow 2).aestronglyMeasurable.mul hm.aestronglyMeasurable).mul
    (hp.add hq)).mul_const _

private theorem area_finite : IsFiniteMeasure area := by
  have h : {z : ℂ | normSq z < 1} = Metric.ball (0:ℂ) 1 := by
    ext z
    simp only [Set.mem_setOf_eq, Metric.mem_ball, dist_zero_right, normSq_eq_norm_sq]
    constructor <;> intro h <;> nlinarith [norm_nonneg z]
  constructor
  rw [area, Measure.restrict_apply_univ, h, Complex.volume_ball]
  simp

/-- Local boundedness of Q controls the center. On the outer annulus
the splitting formula controls Q by U and P without a singular factor. -/
theorem igain (hm : Integrable m area) (hP : AEStronglyMeasurable P area)
    (hQ : AEStronglyMeasurable Q area)
    (ip : Integrable (fun z => normSq (P z)) area)
    (imass : Integrable (fun z => m z * normSq (U z (P z) (Q z))) area)
    (cap : ∀ᵐ z ∂area, d z^2 * m z ≤ 28/33) (hn : ∀ᵐ z ∂area, 0 ≤ m z)
    (bound : ∃ C : ℝ, ∀ z : ℂ, normSq z ≤ 1/2 → normSq (Q z) ≤ C) :
    Integrable (fun z => gain z (P z) (Q z) (m z)) area := by
  obtain ⟨C, hC⟩ := bound
  letI := area_finite
  refine (((integrable_const (μ := area) |C|).add (ip.const_mul 3)).add
    (imass.const_mul 4)).mono' (gain_meas hm hP hQ) ?_
  filter_upwards [disk_support, cap, hn] with z hz hc h
  exact gain_bound hz h hc (hC z)

end
end HotSpots.Gain3



namespace HotSpots.Derivative3
open Complex Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff Topology
open HotSpots.Transfer HotSpots.Wirtinger
noncomputable section

/-- Native derivatives and finite data of the splitting component. Smoothness is
only required off the center. The last three equalities name the energies. -/
structure SplitData (P : ℂ → ℂ) (T Tx R : ℝ) where
  smooth : ∀ z ∈ DiskWeak.disk, ContDiffAt ℝ 2 P z
  center : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, normSq z ≤ 1/2 → ‖P z - P 0‖ ≤ C * ‖z‖
  iP : Integrable (fun z => normSq (P z)) area
  iX : Integrable (fun z => normSq (2*z*P z+z^2*D P z)+normSq (D P z)) area
  iU : Integrable (fun z => normSq (P z+z*D P z)) area
  iA : Integrable (fun z => Split.d z^2 * normSq (Db P z)) area
  eX : (∫ z, normSq (2*z*P z+z^2*D P z)+normSq (D P z) ∂area) = 2*Tx^2
  eU : (∫ z, normSq (P z+z*D P z) ∂area) = T^2
  eA : (∫ z, Split.d z^2 * normSq (Db P z) ∂area) = R

private theorem W_support (a : ℂ) (f : ℂ → ℂ) : tsupport (W a f) ⊆ tsupport f := by
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro z hz
  by_contra h
  apply hz
  unfold W
  rw [(not_mem_tsupport_iff_eventuallyEq.mp h).fderiv_eq]
  simp

private theorem W_smooth (a : ℂ) {f : ℂ → ℂ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (W a f) := by
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  exact contDiff_const.mul ((hd.clm_apply contDiff_const).add
    (contDiff_const.mul (hd.clm_apply contDiff_const)))

private theorem W_int (a : ℂ) {f : ℂ → ℂ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    Integrable (fun z => normSq (W a f z)) area := by
  have ht := hc.of_isClosed_subset (isClosed_tsupport _) (W_support a f)
  exact (Continuous.integrable_of_hasCompactSupport
    (continuous_normSq.comp (W_smooth a hf).continuous)
    (HasCompactSupport.intro ht (by
      intro z hz
      have h := (not_mem_tsupport_iff_eventuallyEq.mp hz).eq_of_nhds
      simp [h]))).restrict

/-- For a compactly supported C² map, the real part of a single divergence
is the difference of the squared norms of its Wirtinger derivatives. -/
private def current (f : ℂ → ℂ) (z : ℂ) :=
  D f z * conj (f z) - f z * conj (Db f z)

private theorem current_identity {f : ℂ → ℂ} (hf : ContDiff ℝ 2 f) (z : ℂ) :
    (Db (current f) z).re = normSq (D f z) - normSq (Db f z) := by
  have hf' := hf.differentiable (by norm_num) z
  have h1 := w_diff I (hf.contDiffAt (x := z))
  have h2 := w_diff (-I) (hf.contDiffAt (x := z))
  change DifferentiableAt ℝ (D f) z at h2
  have h3 : DifferentiableAt ℝ (fun x => conj (f x)) z :=
    conjCLE.hasFDerivAt.differentiableAt.comp z hf'
  have h4 : DifferentiableAt ℝ (fun x => conj (Db f x)) z :=
    conjCLE.hasFDerivAt.differentiableAt.comp z h1
  unfold current
  change (W I _ z).re = _
  rw [w_sub _ (h2.mul h3) (hf'.mul h4),
      w_mul _ h2 h3, w_mul _ hf' h4]
  have hc : W I (fun x => conj (f x)) z = conj (D f z) := DiskWeak.Db_conj_fun hf'
  have hc' : W I (fun x => conj (Db f x)) z = conj (D (Db f) z) :=
    DiskWeak.Db_conj_fun h1
  rw [hc,hc']
  unfold D Db
  rw [w_commute I (-I) hf.contDiffAt, mul_conj, mul_conj]
  simp only [sub_re, add_re, mul_re, conj_re, conj_im, ofReal_re]
  ring

private theorem compact_energy {f : ℂ → ℂ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ {z | normSq z < 1}) :
    (∫ z, normSq (D f z) ∂area) = ∫ z, normSq (Db f z) ∂area := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hcurr : ContDiff ℝ 1 (current f) := ((W_smooth (-I) hf).mul
    (conjCLE.contDiff.comp hf1)).sub (hf1.mul (conjCLE.contDiff.comp (W_smooth I hf)))
  have hsub : tsupport (current f) ⊆ tsupport f := by
    refine closure_minimal ?_ (isClosed_tsupport _)
    intro z h
    by_contra hab
    have h0 : f z = 0 := (not_mem_tsupport_iff_eventuallyEq.mp hab).eq_of_nhds
    apply h
    simp [current,h0]
  have hcc := hc.of_isClosed_subset (isClosed_tsupport _) hsub
  have hder : tsupport (Db (current f)) ⊆ tsupport (current f) :=
    W_support I (current f)
  have hdi : Integrable (Db (current f)) volume := by
    have hd := hcurr.continuous_fderiv le_rfl
    exact (continuous_const.mul ((hd.clm_apply continuous_const).add
      (continuous_const.mul (hd.clm_apply continuous_const)))).integrable_of_hasCompactSupport
        (hcc.of_isClosed_subset (isClosed_tsupport _) hder)
  have di : Integrable (fun z => normSq (D f z)) area := W_int (-I) hf hc
  have bi : Integrable (fun z => normSq (Db f z)) area := W_int I hf hc
  rw [← sub_eq_zero, ← integral_sub di bi]
  have hh : (fun z => normSq (D f z) - normSq (Db f z)) =
      (fun z => RCLike.re (Db (current f) z)) := funext fun z => (current_identity hf z).symm
  unfold area
  rw [hh,setIntegral_eq_integral_of_forall_compl_eq_zero,integral_re hdi,
      DiskWeak.integral_Db_zero hcurr hcc,map_zero]
  intro z hz
  have h : z ∉ tsupport (Db (current f)) := fun ha => hz (hs (hsub (hder ha)))
  rw [show Db (current f) z = 0 from (not_mem_tsupport_iff_eventuallyEq.mp h).eq_of_nhds,
    map_zero]

private theorem multiply_id {f : ℂ → ℂ} (hf : ContDiff ℝ 2 f) {a : ℂ}
    (z : ℂ) :
    W a (fun y => y*f y) z = W a (fun y => y) z * f z + z * W a f z :=
  w_mul a differentiableAt_id (hf.differentiable (by norm_num) z)

theorem compact_test {f : ℂ → ℂ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ {z | normSq z < 1}) :
    (∫ z, Cutoff.diff z (f z) (D f z) (Db f z) ∂area) = 0 := by
  let g := fun z => z*f z
  let k := fun z => z*g z
  have hg : ContDiff ℝ 2 g := contDiff_id.mul hf
  have hk : ContDiff ℝ 2 k := contDiff_id.mul hg
  have hgc : HasCompactSupport g := hc.mul_left (f := fun z => z)
  have hkc : HasCompactSupport k := hgc.mul_left (f := fun z => z)
  have hgs : tsupport g ⊆ {z | normSq z < 1} :=
    (tsupport_mul_subset_right (f := fun z => z) (g := f)).trans hs
  have hks : tsupport k ⊆ {z | normSq z < 1} :=
    (tsupport_mul_subset_right (f := fun z => z) (g := g)).trans hgs
  have eg (z : ℂ) : normSq (D g z) = normSq (f z+z*D f z) := by
    unfold D g
    rw [multiply_id hf, D_id, one_mul]
  have ek (z : ℂ) : normSq (D k z) = normSq (2*z*f z+z^2*D f z) := by
    unfold D k
    rw [multiply_id hg, D_id, multiply_id hf, D_id]
    unfold g
    congr 1
    ring
  have eg' (z : ℂ) : normSq (Db g z) = normSq z * normSq (Db f z) := by
    unfold Db g
    rw [multiply_id hf, Db_id, zero_mul, zero_add, normSq_mul]
  have ek' (z : ℂ) : normSq (Db k z) = normSq z^2 * normSq (Db f z) := by
    unfold Db k
    rw [multiply_id hg, Db_id, zero_mul, zero_add, normSq_mul, multiply_id hf, Db_id,
      zero_mul, zero_add, normSq_mul, sq, mul_assoc]
  have h1 := compact_energy hg hgc hgs
  have h2 := compact_energy hk hkc hks
  have i1 : Integrable (fun z => normSq (D g z)) area := W_int (-I) hg hgc
  have i2 : Integrable (fun z => normSq (D k z)) area := W_int (-I) hk hkc
  have j1 : Integrable (fun z => normSq (Db g z)) area := W_int I hg hgc
  have j2 : Integrable (fun z => normSq (Db k z)) area := W_int I hk hkc
  simp only [eg,eg',ek,ek'] at h1 h2 i1 i2 j1 j2
  exact Cutoff.compact_difference f (D f) (Db f) (W_int (-I) hf hc) i1 i2
    (W_int I hf hc) j1 j2 (compact_energy hf hc hs) h1 h2

/-- The cutoff equals zero through radius parameter 1 and equals one
from parameter 2 onward. -/
def θ (x : ℝ) := Real.smoothTransition (x-1)

private theorem θ_smooth : ContDiff ℝ 2 θ :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
private theorem θ_zero {x : ℝ} (hx : x ≤ 1) : θ x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)
private theorem θ_one {x : ℝ} (hx : 2 ≤ x) : θ x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)
private theorem θ_range (x : ℝ) : 0 ≤ θ x ∧ θ x ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

private theorem θ_bd : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, 0 ≤ x → ‖deriv θ x‖ ≤ B := by
  obtain ⟨b,hb⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 2)).exists_bound_of_continuousOn
    (θ_smooth.continuous_deriv (by norm_num)).continuousOn
  refine ⟨max b 0,le_max_right _ _,fun x hx => ?_⟩
  by_cases h : x ≤ 2
  · exact (hb _ ⟨hx,h⟩).trans (le_max_left _ _)
  have he : θ =ᶠ[𝓝 x] (fun _ => 1) :=
    (lt_mem_nhds (lt_of_not_ge h) : Set.Ioi (2:ℝ) ∈ 𝓝 x).mono fun _ hy => θ_one hy.le
  rw [he.deriv_eq, deriv_const', norm_zero]
  exact le_max_right _ _

private theorem ns_smooth : ContDiff ℝ 2 (fun z : ℂ => normSq z) := by
  simp only [normSq_apply]
  exact (reCLM.contDiff.mul reCLM.contDiff).add (imCLM.contDiff.mul imCLM.contDiff)

private theorem d_smooth : ContDiff ℝ 2 Split.d := contDiff_const.sub ns_smooth

private def scale (n : ℕ) := (n : ℝ) + 4

private theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

private def χ (n : ℕ) (r : ℂ → ℝ) (z : ℂ) : ℂ := θ (scale n * r z)

private theorem χ_smooth (n : ℕ) {r : ℂ → ℝ} (hr : ContDiff ℝ 2 r) :
    ContDiff ℝ 2 (χ n r) :=
  ofRealCLM.contDiff.comp (θ_smooth.comp (contDiff_const.mul hr))

private theorem χ_le (n : ℕ) (r : ℂ → ℝ) (z : ℂ) : ‖χ n r z‖ ≤ 1 := by
  unfold χ
  rw [norm_real, Real.norm_eq_abs,abs_of_nonneg (θ_range _).1]
  exact (θ_range _).2

private theorem radial_W {r : ℂ → ℝ} (hr : ContDiff ℝ 2 r) (n : ℕ) (z a : ℂ) :
    W a (χ n r) z = ((deriv θ (scale n * r z) * scale n : ℝ) : ℂ) *
      W a (fun y => (r y : ℂ)) z := by
  have hd := (hr.differentiable (by norm_num) z).hasFDerivAt
  have hm := hd.const_mul (scale n)
  have ht := (θ_smooth.differentiable (by norm_num) (scale n * r z)).hasDerivAt
  have h1 := ofRealCLM.hasFDerivAt.comp z (ht.comp_hasFDerivAt z hm)
  have h2 := ofRealCLM.hasFDerivAt.comp z hd
  change HasFDerivAt (χ n r) _ z at h1
  change HasFDerivAt (fun y => (r y : ℂ)) _ z at h2
  unfold W
  rw [h1.fderiv,h2.fderiv]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    ofRealCLM_apply,ofReal_mul]
  ring

private theorem d_W {a : ℂ} (ha : a = -I ∨ a = I) (z : ℂ) :
    ‖W a (fun y => (Split.d y : ℂ)) z‖ = ‖z‖ := by
  rw [show (fun y => (Split.d y : ℂ)) = Wirtinger.d from funext fun y => (d_eq y).symm]
  rcases ha with rfl|rfl
  · rw [D_d,norm_neg,norm_conj]
  · rw [Db_d,norm_neg]

private theorem ns_W {a : ℂ} (ha : a = -I ∨ a = I) (z : ℂ) :
    ‖W a (fun y => (normSq y : ℂ)) z‖ = ‖z‖ := by
  have h : (fun y => (normSq y : ℂ)) = fun y => 1 - Wirtinger.d y := by
    ext y : 1
    simp [d_eq]
  rw [h,w_sub _ (differentiableAt_const _) (d_differentiable z),w_const,zero_sub,norm_neg]
  rcases ha with rfl|rfl
  · rw [D_d,norm_neg,norm_conj]
  · rw [Db_d,norm_neg]

private theorem radial_W_zero {r : ℂ → ℝ} (hr : Continuous r) {n : ℕ} {z : ℂ}
    (h : 2 < scale n * r z) (a : ℂ) : W a (χ n r) z = 0 := by
  have he : χ n r =ᶠ[𝓝 z] fun _ => 1 := by
    have hc : Continuous (fun y => scale n * r y) := continuous_const.mul hr
    filter_upwards [(hc.tendsto z).eventually (lt_mem_nhds h)] with y hy
    simp [χ,θ_one hy.le]
  unfold W
  rw [he.fderiv_eq]
  simp

private theorem radial_bd {B : ℝ} (hθ : ∀ x, 0 ≤ x → ‖deriv θ x‖ ≤ B)
    {n : ℕ} {r : ℂ → ℝ} (hr : ContDiff ℝ 2 r) {a z : ℂ}
    (hw : ‖W a (fun y => (r y : ℂ)) z‖ = ‖z‖) (hz : 0 ≤ r z) :
    ‖W a (χ n r) z‖ ≤ B * scale n * ‖z‖ := by
  rw [radial_W hr,norm_mul,hw,norm_real,norm_mul,Real.norm_eq_abs (scale n),
    abs_of_pos (scale_pos _)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hθ _ (mul_nonneg (scale_pos _).le hz)) (scale_pos _).le)
    (norm_nonneg _)

private def coreFn (P : ℂ → ℂ) (n : ℕ) (z : ℂ) :=
  χ n (fun y => normSq y) z * (P z - P 0) + P 0

/-- Freeze P near the puncture and then cut off in the boundary layer. -/
def approx (P : ℂ → ℂ) (n : ℕ) (z : ℂ) := χ n Split.d z * coreFn P n z

private theorem approx_out (P : ℂ → ℂ) (n : ℕ) {z : ℂ} (hz : ¬ normSq z < 1) :
    approx P n =ᶠ[𝓝 z] fun _ => 0 := by
  have hd : Split.d z ≤ 0 := sub_nonpos.mpr (le_of_not_gt hz)
  have hh : scale n * Split.d z < 1 :=
    lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (scale_pos _).le hd) zero_lt_one
  have hc : Continuous (fun y => scale n * Split.d y) := continuous_const.mul d_smooth.continuous
  filter_upwards [(hc.tendsto z).eventually (gt_mem_nhds hh)] with y hy
  simp [approx,χ,θ_zero hy.le]

private theorem approx_smooth {P : ℂ → ℂ} (hs : ∀ z ∈ DiskWeak.disk, ContDiffAt ℝ 2 P z)
    (n : ℕ) : ContDiff ℝ 2 (approx P n) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : normSq z < 1
  · apply (χ_smooth n d_smooth).contDiffAt.mul
    by_cases hz0 : z = 0
    · subst z
      apply (contDiffAt_const (c := P 0)).congr_of_eventuallyEq
      have hc : Continuous (fun y => scale n * normSq y) := continuous_const.mul continuous_normSq
      have hh : scale n * normSq 0 < 1 := by simp
      filter_upwards [(hc.tendsto 0).eventually (gt_mem_nhds hh)] with y hy
      simp [coreFn,χ,θ_zero hy.le]
    exact ((χ_smooth n ns_smooth).contDiffAt.mul
      ((hs z ⟨hz0,hz⟩).sub contDiffAt_const)).add contDiffAt_const
  exact contDiffAt_const.congr_of_eventuallyEq (approx_out P n hz)

private theorem approx_supp (P : ℂ → ℂ) (n : ℕ) :
    tsupport (approx P n) ⊆ {z | normSq z < 1} := by
  intro z hz
  by_contra h
  exact (not_mem_tsupport_iff_eventuallyEq.mpr (approx_out P n h)) hz

private theorem unit_subset : {z : ℂ | normSq z < 1} ⊆ Metric.closedBall (0:ℂ) 1 := by
  intro z hz
  change normSq z < 1 at hz
  rw [Metric.mem_closedBall,dist_zero_right]
  rw [normSq_eq_norm_sq] at hz
  nlinarith [norm_nonneg z]

private theorem approx_compact (P : ℂ → ℂ) (n : ℕ) : HasCompactSupport (approx P n) :=
  (isCompact_closedBall (0:ℂ) 1).of_isClosed_subset (isClosed_tsupport _) ((approx_supp P n).trans unit_subset)

private theorem ae_interior : ∀ᵐ z ∂area, z ∈ DiskWeak.disk := by
  have he : ∀ᵐ z ∂(volume : Measure ℂ), z ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [ae_restrict_of_ae he, ae_restrict_mem
    (measurableSet_lt continuous_normSq.measurable (measurable_const (a := (1:ℝ))))] with z hz hz'
  exact ⟨hz,hz'⟩

theorem approx_agree (P : ℂ → ℂ) :
    ∀ᵐ z ∂area, ∀ᶠ n in atTop, approx P n z = P z ∧
      D (approx P n) z = D P z ∧ Db (approx P n) z = Db P z := by
  filter_upwards [ae_interior] with z hz
  have hsc : Tendsto scale atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop b)] with n hn
    exact hn.trans (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 4))
  have hh : 0 < Split.d z := sub_pos.mpr hz.2
  filter_upwards [(hsc.atTop_mul_const hh).eventually (eventually_gt_atTop 2),
    (hsc.atTop_mul_const (normSq_pos.mpr hz.1)).eventually (eventually_gt_atTop 2)] with n hn hm
  have he : approx P n =ᶠ[𝓝 z] P := by
    have h1 : Continuous (fun y => scale n * Split.d y) := continuous_const.mul d_smooth.continuous
    have h2 : Continuous (fun y => scale n * normSq y) := continuous_const.mul continuous_normSq
    filter_upwards [(h1.tendsto z).eventually (lt_mem_nhds hn),
      (h2.tendsto z).eventually (lt_mem_nhds hm)] with y hy hy'
    simp [approx,coreFn,χ,θ_one hy.le,θ_one hy'.le]
  refine ⟨he.eq_of_nhds,?_,?_⟩ <;> simp only [D,Db,W,he.fderiv_eq]

private theorem core_le (P : ℂ → ℂ) (n : ℕ) (z : ℂ) :
    ‖coreFn P n z‖ ≤ ‖P z‖ + 2*‖P 0‖ := by
  unfold coreFn
  apply le_trans (norm_add_le _ _)
  rw [norm_mul]
  have h := mul_le_of_le_one_left (norm_nonneg (P z - P 0))
    (χ_le n (fun y => normSq y) z)
  linarith [norm_sub_le (P z) (P 0)]

private theorem inner_est {P : ℂ → ℂ} {B C : ℝ} (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hθ : ∀ x, 0 ≤ x → ‖deriv θ x‖ ≤ B)
    (hC : ∀ z : ℂ, normSq z ≤ 1/2 → ‖P z - P 0‖ ≤ C * ‖z‖)
    (n : ℕ) (z : ℂ) {a : ℂ} (ha : a = -I ∨ a = I) :
    ‖W a (χ n (fun y => normSq y)) z‖ * ‖P z - P 0‖ ≤ 2*B*C := by
  by_cases h : 2 < scale n * normSq z
  · rw [radial_W_zero ns_smooth.continuous h a,norm_zero,zero_mul]
    positivity
  have hh : normSq z ≤ 1/2 := by
    have hs : 4 ≤ scale n := by unfold scale; simp
    nlinarith [mul_le_mul_of_nonneg_right hs (normSq_nonneg z)]
  calc
    _ ≤ B * scale n * ‖z‖ * (C * ‖z‖) :=
      mul_le_mul (radial_bd hθ ns_smooth (ns_W ha z) (normSq_nonneg z))
        (hC z hh) (norm_nonneg _) (by have := scale_pos n; positivity)
    _ = scale n * normSq z * (B*C) := by rw [normSq_eq_norm_sq]; ring
    _ ≤ _ := by rw [mul_assoc 2]; exact mul_le_mul_of_nonneg_right (le_of_not_gt h) (by positivity)

private theorem outer_est {B : ℝ} (hb : 0 ≤ B)
    (hθ : ∀ x, 0 ≤ x → ‖deriv θ x‖ ≤ B)
    (n : ℕ) {z : ℂ} (hz : normSq z < 1) {a : ℂ} (ha : a = -I ∨ a = I) :
    Split.d z * ‖W a (χ n Split.d) z‖ ≤ 2*B := by
  have hd : 0 ≤ Split.d z := (sub_pos.mpr hz).le
  have hnorm : ‖z‖ ≤ 1 := by
    rw [normSq_eq_norm_sq] at hz
    nlinarith [norm_nonneg z]
  by_cases h : 2 < scale n * Split.d z
  · rw [radial_W_zero d_smooth.continuous h a,norm_zero,mul_zero]
    positivity
  have hs := scale_pos n
  calc
    _ ≤ Split.d z * (B * scale n * ‖z‖) :=
      mul_le_mul_of_nonneg_left (radial_bd hθ d_smooth (d_W ha z) hd) hd
    _ ≤ Split.d z * (B * scale n) :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) hnorm) hd
    _ = scale n * Split.d z * B := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_of_not_gt h) hb

private theorem bound_W {P : ℂ → ℂ} {B C : ℝ} (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hθ : ∀ x, 0 ≤ x → ‖deriv θ x‖ ≤ B)
    (hC : ∀ z : ℂ, normSq z ≤ 1/2 → ‖P z - P 0‖ ≤ C * ‖z‖)
    (n : ℕ) {z : ℂ} (hz : normSq z < 1) (hp : DifferentiableAt ℝ P z)
    {a : ℂ} (ha : a = -I ∨ a = I) :
    Split.d z * ‖W a (approx P n) z‖ ≤
      2*B*(‖P z‖+2*‖P 0‖) + (2*B*C + Split.d z * ‖W a P z‖) := by
  have hd : 0 ≤ Split.d z := (sub_pos.mpr hz).le
  have hd1 : Split.d z ≤ 1 := sub_le_self _ (normSq_nonneg z)
  have ho := (χ_smooth n d_smooth).differentiable (by norm_num) z
  have hi := (χ_smooth n ns_smooth).differentiable (by norm_num) z
  have h0 : DifferentiableAt ℝ (coreFn P n) z :=
    (hi.mul (hp.sub (differentiableAt_const _))).add (differentiableAt_const _)
  have h1 : ‖W a (coreFn P n) z‖ ≤ 2*B*C + ‖W a P z‖ := by
    unfold coreFn
    rw [w_add _ (hi.mul (hp.sub (differentiableAt_const _))) (differentiableAt_const _),
      w_const,add_zero,w_mul _ hi (hp.sub (differentiableAt_const _)),
      w_sub _ hp (differentiableAt_const _),w_const,sub_zero]
    refine le_trans (norm_add_le _ _) ?_
    rw [norm_mul,norm_mul]
    exact add_le_add (inner_est hb hc hθ hC n z ha)
      (mul_le_of_le_one_left (norm_nonneg _) (χ_le _ _ _))
  unfold approx
  rw [w_mul _ ho h0]
  refine le_trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) hd) ?_
  rw [norm_mul,norm_mul,mul_add,← mul_assoc (Split.d z)]
  apply add_le_add
  · exact mul_le_mul (outer_est hb hθ n hz ha) (core_le P n z) (norm_nonneg _) (by positivity)
  · have ht := (mul_le_of_le_one_left (norm_nonneg (W a (coreFn P n) z))
      (χ_le n Split.d z)).trans h1
    apply le_trans (mul_le_mul_of_nonneg_left ht hd)
    rw [mul_add]
    exact add_le_add (mul_le_of_le_one_left (by positivity) hd1) le_rfl

private def pBound (P : ℂ → ℂ) (z : ℂ) := 2*normSq (P z)+8*normSq (P 0)

private theorem pBound_ge (P : ℂ → ℂ) (z : ℂ) :
    (‖P z‖ + 2*‖P 0‖)^2 ≤ pBound P z := by
  unfold pBound
  rw [normSq_eq_norm_sq, normSq_eq_norm_sq]
  nlinarith [sq_nonneg (‖P z‖ - 2*‖P 0‖)]

private theorem approximate_bound (P : ℂ → ℂ) (n : ℕ) (z : ℂ) :
    normSq (approx P n z) ≤ pBound P z := by
  rw [normSq_eq_norm_sq]
  apply le_trans _ (pBound_ge _ _)
  apply pow_le_pow_left₀ (norm_nonneg _)
  unfold approx
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (χ_le _ _ _)).trans (core_le P n z)

private theorem three_squares (x y z : ℝ) :
    (x+(y+z))^2 ≤ 3*x^2+3*y^2+3*z^2 := by
  nlinarith [sq_nonneg (x-y),sq_nonneg (y-z),sq_nonneg (x-z)]

private theorem approx_derivative_bound {P : ℂ → ℂ} {B C : ℝ} (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hθ : ∀ x, 0 ≤ x → ‖deriv θ x‖ ≤ B)
    (hC : ∀ z : ℂ, normSq z ≤ 1/2 → ‖P z - P 0‖ ≤ C * ‖z‖)
    (n : ℕ) {z : ℂ} (hz : normSq z < 1) (hp : DifferentiableAt ℝ P z)
    {a : ℂ} (ha : a = -I ∨ a = I) :
    Split.d z ^ 2 * normSq (W a (approx P n) z) ≤
      3*(2*B)^2*pBound P z+3*(2*B*C)^2+3*(Split.d z^2 * normSq (W a P z)) := by
  have hd : 0 ≤ Split.d z := (sub_pos.mpr hz).le
  have he := bound_W hb hc hθ hC n hz hp ha
  rw [normSq_eq_norm_sq,← mul_pow]
  apply le_trans (pow_le_pow_left₀ (by positivity) he 2)
  apply le_trans (three_squares _ _ _)
  rw [mul_pow (2*B), mul_pow (Split.d z),← mul_assoc 3 ((2*B)^2),normSq_eq_norm_sq]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (pBound_ge P z) (by positivity))
    (le_refl _)) (le_refl _)

/-- The global integrable majorant includes a constant term from freezing
P at zero, the L² mass of P, and the two supplied derivative energies. -/
private def bound (P : ℂ → ℂ) (B C : ℝ) (z : ℂ) :=
  (1+6*(2*B)^2)*pBound P z + 6*(2*B*C)^2 +
    3*((normSq (2*z*P z+z^2*D P z)+normSq (D P z)) + Split.d z^2 * normSq (Db P z))

private theorem approx_bound {P : ℂ → ℂ} {B C : ℝ} (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hθ : ∀ x, 0 ≤ x → ‖deriv θ x‖ ≤ B)
    (hC : ∀ z : ℂ, normSq z ≤ 1/2 → ‖P z - P 0‖ ≤ C * ‖z‖)
    (hs : ∀ z ∈ DiskWeak.disk, ContDiffAt ℝ 2 P z)
    (n : ℕ) : ∀ᵐ z ∂area, normSq (approx P n z) +
      Split.d z^2 * (normSq (D (approx P n) z) + normSq (Db (approx P n) z)) ≤ bound P B C z := by
  filter_upwards [ae_interior] with z hz
  have hp := (hs z hz).differentiableAt (by norm_num)
  have ha := approx_derivative_bound hb hc hθ hC n hz.2 hp (a := -I) (Or.inl rfl)
  have hv := approx_derivative_bound hb hc hθ hC n hz.2 hp (a := I) (Or.inr rfl)
  have hd : 0 ≤ Split.d z := (sub_pos.mpr hz.2).le
  have hd1 : Split.d z ≤ 1 := sub_le_self _ (normSq_nonneg z)
  have hd2 : Split.d z ^ 2 ≤ 1 := by nlinarith
  have ht := mul_le_of_le_one_left (normSq_nonneg (W (-I) P z)) hd2
  have hx := normSq_nonneg (2*z*P z+z^2*W (-I) P z)
  unfold bound D Db
  linarith only [ha,hv,ht,hx,approximate_bound P n z]

private theorem area_const (c : ℝ) : Integrable (fun _ => c) area :=
  integrableOn_const.mpr (Or.inr ((measure_mono unit_subset).trans_lt measure_closedBall_lt_top))

private theorem bound_int {P : ℂ → ℂ} {T Tx R : ℝ} (a : SplitData P T Tx R) (B C : ℝ) :
    Integrable (bound P B C) area := by
  have hp : Integrable (pBound P) area := (a.iP.const_mul 2).add (area_const _)
  exact ((hp.const_mul _).add (area_const _)).add ((a.iX.add a.iA).const_mul 3)

private theorem measurable_diff {f : ℂ → ℂ} (hf : ContDiff ℝ 2 f) :
    AEStronglyMeasurable (fun z => Cutoff.diff z (f z) (D f z) (Db f z)) area := by
  have hd : Continuous (D f) := (W_smooth (-I) hf).continuous
  have hb : Continuous (Db f) := (W_smooth I hf).continuous
  have h1 := continuous_normSq.comp
    ((((continuous_const (y:=(2:ℂ))).mul continuous_id).mul hf.continuous).add ((continuous_id.pow 2).mul hd))
  have h2 := continuous_normSq.comp hd
  have h3 := (continuous_const (y:=(2:ℝ))).mul (continuous_normSq.comp (hf.continuous.add (continuous_id.mul hd)))
  have h4 := (d_smooth.continuous.pow 2).mul (continuous_normSq.comp hb)
  exact (((h1.add h2).sub h3).sub h4).aestronglyMeasurable

/-- Construct all three approximating sequences rather than postulating
compactly supported integral identities, majorization, or agreement. -/
def build {P : ℂ → ℂ} {T Tx R : ℝ} (a : SplitData P T Tx R) :
    Transfer.DerivativeData P T Tx R := by
  let B := Classical.choose θ_bd
  let C := Classical.choose a.center
  have hB := Classical.choose_spec θ_bd
  have hC := Classical.choose_spec a.center
  exact {
    t := D P
    v := Db P
    Pn := approx P
    tn := fun n => D (approx P n)
    vn := fun n => Db (approx P n)
    b := bound P B C
    ib := bound_int a B C
    meas := fun n => measurable_diff (approx_smooth a.smooth n)
    compact := fun n => compact_test (approx_smooth a.smooth n)
      (approx_compact P n) (approx_supp P n)
    bound := approx_bound hB.1 hC.1 hB.2 hC.2 a.smooth
    agree := approx_agree P
    iX := a.iX
    iU := a.iU
    iA := a.iA
    eX := a.eX
    eU := a.eU
    eA := a.eA }

/-- End of the cutoff argument in Section 4. -/
theorem energy_identity {P : ℂ → ℂ} {T Tx R : ℝ} (a : SplitData P T Tx R) :
    Tx^2-T^2 = R/2 :=
  Transfer.stokes_limit (build a) Transfer.disk_support

end
end HotSpots.Derivative3



namespace HotSpots.Derivative3
open Complex Filter MeasureTheory Set Metric
open scoped ComplexConjugate ContDiff Topology
open HotSpots.Transfer HotSpots.Wirtinger
noncomputable section

/-- The real derivative at a point where the antiholomorphic derivative
vanishes is multiplication by the holomorphic derivative at that point. -/
theorem linear_at_center {S : ℂ → ℂ} (h : Db S 0 = 0) (z : ℂ) :
    fderiv ℝ S 0 z = z * D S 0 := by
  have h1 : fderiv ℝ S 0 1 = D S 0 := by
    unfold Db W at h
    unfold D W
    linear_combination h
  have h2 : fderiv ℝ S 0 I = I * D S 0 := by
    unfold Db W at h
    unfold D W
    linear_combination -I * h + (fderiv ℝ S 0 I) * Complex.I_sq
  have hz : z.re • (1 : ℂ) + z.im • I = z := by
    rw [real_smul, real_smul, mul_one, re_add_im]
  calc
    _ = fderiv ℝ S 0 (z.re • (1 : ℂ) + z.im • I) := congrArg _ hz.symm
    _ = _ := by
      rw [map_add, map_smul, map_smul, h1, h2, real_smul, real_smul, ← mul_assoc, ← add_mul, re_add_im]

theorem split_smooth {S P : ℂ → ℂ}
    (hs : ∀ z : ℂ, normSq z < 1 → ContDiffAt ℝ 2 S z)
    (he : ∀ z : ℂ, normSq z < 1 → S z = z * P z) :
    ∀ z ∈ DiskWeak.disk, ContDiffAt ℝ 2 P z := by
  intro z hz
  apply ((hs z hz.2).mul (contDiffAt_inv ℝ hz.1)).congr_of_eventuallyEq
  filter_upwards [continuousAt_id.eventually_ne hz.1,
    (continuous_normSq.tendsto z).eventually (gt_mem_nhds hz.2)] with x hx hx'
  change x ≠ 0 at hx
  change P x = S x * x⁻¹
  rw [← div_eq_mul_inv,he x hx',mul_div_cancel_left₀ _ hx]

/-- Twice differentiability of S gives a quadratic Taylor remainder.
After division by z this controls the cutoff error at the puncture. -/
theorem split_center {S P : ℂ → ℂ}
    (hs : ∀ z : ℂ, normSq z < 1 → ContDiffAt ℝ 2 S z)
    (he : ∀ z : ℂ, normSq z < 1 → S z = z * P z)
    (hd : Db S 0 = 0) (hp : P 0 = D S 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, normSq z ≤ 1/2 → ‖P z - P 0‖ ≤ C * ‖z‖ := by
  let K := closedBall (0 : ℂ) (3/4)
  have hK : ∀ z ∈ K, normSq z < 1 := by
    intro z hz
    have h : ‖z‖ ≤ 3/4 := by simpa using (mem_closedBall.mp hz)
    rw [normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]
  have hD : ∀ z ∈ K, ContDiffAt ℝ 1 (fderiv ℝ S) z :=
    fun z hz => (hs z (hK z hz)).fderiv_right (by norm_num)
  have hdd : ContinuousOn (fderiv ℝ (fderiv ℝ S)) K := fun z hz =>
    ((hD z hz).fderiv_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : ℂ) (3/4)).exists_bound_of_continuousOn (f := fderiv ℝ (fderiv ℝ S)) hdd
  have h0 : (0 : ℂ) ∈ K := mem_closedBall_self (by norm_num)
  have hc := (norm_nonneg _).trans (hC 0 h0)
  refine ⟨C,hc,?_⟩
  intro z hz
  by_cases hz0 : z = 0
  · simp [hz0]
  have hsub : closedBall (0 : ℂ) ‖z‖ ⊆ K := by
    apply closedBall_subset_closedBall
    rw [normSq_eq_norm_sq] at hz
    nlinarith
  have hL : ∀ x ∈ closedBall (0 : ℂ) ‖z‖,
      ‖fderiv ℝ S x - fderiv ℝ S 0‖ ≤ C * ‖z‖ := by
    intro x hx
    have h := (convex_closedBall (0 : ℂ) (3/4)).norm_image_sub_le_of_norm_fderiv_le
      (fun y hy => (hD y hy).differentiableAt le_rfl) hC h0 (hsub hx)
    rw [sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by simpa using (mem_closedBall.mp hx)) hc)
  have h := (convex_closedBall (0 : ℂ) ‖z‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun y hy => (hs y (hK y (hsub hy))).differentiableAt (by norm_num))
    hL (mem_closedBall_self (norm_nonneg z)) (show z ∈ closedBall (0 : ℂ) ‖z‖ by simp)
  rw [he z (by linarith), he 0 (by simp), zero_mul, sub_zero, sub_zero,
    linear_at_center hd, ← hp, ← mul_sub, norm_mul, mul_comm ‖z‖] at h
  exact le_of_mul_le_mul_right h (norm_pos_iff.mpr hz0)

private theorem area_ne_zero : ∀ᵐ z : ℂ ∂area, z ≠ 0 := by
  apply ae_restrict_of_ae
  rw [ae_iff]
  simpa only [not_not] using (measure_singleton (μ := (volume : Measure ℂ)) (0 : ℂ))

private theorem area_open : ∀ᵐ z : ℂ ∂area, normSq z < 1 :=
  ae_restrict_mem (measurableSet_lt continuous_normSq.measurable
      (measurable_const (a := (1:ℝ))))

theorem split_Db {S P : ℂ → ℂ}
    (hs : ∀ z : ℂ, normSq z < 1 → ContDiffAt ℝ 2 S z)
    (he : ∀ z : ℂ, normSq z < 1 → S z = z * P z) :
    (fun z => z * Db P z) =ᵐ[area] Db S := by
  filter_upwards [area_ne_zero,area_open] with z hz hn
  have hP := (split_smooth hs he z ⟨hz,hn⟩).differentiableAt (by norm_num)
  have h : S =ᶠ[𝓝 z] (fun x => x * P x) :=
    ((continuous_normSq.tendsto z).eventually (gt_mem_nhds hn)).mono he
  have h' : Db S z = Db (fun x => x * P x) z := by
    unfold Db W
    rw [h.fderiv_eq]
  rw [h']
  unfold Db
  have hi : DifferentiableAt ℝ (fun x : ℂ => x) z := differentiableAt_id
  rw [w_mul I hi hP, Db_id, zero_mul, zero_add]

/-- After removing the single point of zero area, multiplication by z
exactly cancels the inverse-square part of the density. -/
theorem correction_energy {P g : ℂ → ℂ} (hg : Good g)
    (ha : (fun z => z * Db P z) =ᵐ[area] solution g hg) :
    Integrable (fun z => Split.d z^2 * normSq (Db P z)) area ∧
      (∫ z, Split.d z^2 * normSq (Db P z) ∂area) = correction g hg := by
  have hm : MeasurableSet DiskWeak.disk := (measurableSet_singleton (0 : ℂ)).compl.inter
    (measurableSet_lt continuous_normSq.measurable measurable_const)
  have ho : MeasurableSet {z : ℂ | normSq z < 1} :=
    measurableSet_lt continuous_normSq.measurable measurable_const
  have hn : Measurable (fun z => ENNReal.ofReal ((1 - normSq z)^2 / normSq z)) :=
    (((measurable_const.sub continuous_normSq.measurable).pow_const 2).div
      continuous_normSq.measurable).ennreal_ofReal
  have ht : ∀ᵐ z : ℂ, ENNReal.ofReal ((1 - normSq z)^2 / normSq z) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have he :
      ({z : ℂ | normSq z < 1}.indicator (fun z => Split.d z^2 * normSq (Db P z))) =ᵐ[volume]
      DiskWeak.disk.indicator (fun z =>
        (ENNReal.ofReal ((1 - normSq z)^2 / normSq z)).toReal • ‖solution g hg z‖^2) := by
    filter_upwards [(ae_restrict_iff' ho).mp ha, (ae_restrict_iff' ho).mp area_ne_zero] with z hz hz0
    by_cases h : normSq z < 1
    · have h' : z ≠ 0 := hz0 h
      have heq : z * Db P z = solution g hg z := hz h
      rw [indicator_of_mem (show z ∈ {z : ℂ | normSq z < 1} from h),
        indicator_of_mem (show z ∈ DiskWeak.disk from ⟨h',h⟩), ← heq,
        ENNReal.toReal_ofReal (div_nonneg (sq_nonneg _) (normSq_nonneg _)), smul_eq_mul,
        ← normSq_eq_norm_sq,normSq_mul, ← mul_assoc,
        div_mul_cancel₀ _ (normSq_pos.mpr h').ne']
      rfl
    · rw [indicator_of_not_mem (show z ∉ {z : ℂ | normSq z < 1} from h),
        indicator_of_not_mem (show z ∉ DiskWeak.disk from fun h' => h h'.2)]
  constructor
  · let A : ℂ → ℂ := fun z => solution g hg z
    have hA : MemLp A 2 DiskWeak.μ := Lp.memLp (solution g hg)
    have hi := (memLp_two_iff_integrable_sq_norm hA.1).mp hA
    unfold DiskWeak.μ at hi
    rw [restrict_withDensity hm, integrable_withDensity_iff_integrable_smul' hn (ae_restrict_of_ae ht)] at hi
    unfold area
    exact (integrable_indicator_iff ho).mp (((integrable_indicator_iff hm).mpr hi).congr he.symm)
  · unfold area correction DiskWeak.μ
    rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hn (ae_restrict_of_ae ht) _ hm, ← integral_indicator hm,
      ← integral_indicator ho]
    exact integral_congr_ae he

end
end HotSpots.Derivative3



namespace HotSpots.Derivative3
open Complex Filter MeasureTheory Set Metric
open scoped ComplexConjugate ContDiff Topology
open HotSpots.Transfer HotSpots.Wirtinger
noncomputable section

private theorem ae_punctured : ∀ᵐ z ∂area, z ∈ DiskWeak.disk := by
  have he : ∀ᵐ z ∂(volume : Measure ℂ), z ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [ae_restrict_of_ae he, ae_restrict_mem
    (measurableSet_lt continuous_normSq.measurable (measurable_const (a := (1:ℝ))))] with z hz hz'
  exact ⟨hz,hz'⟩

theorem split_D {S P : ℂ → ℂ}
    (hs : ∀ z : ℂ, normSq z < 1 → ContDiffAt ℝ 2 S z)
    (he : ∀ z : ℂ, normSq z < 1 → S z = z * P z) :
    (fun z => P z + z * D P z) =ᵐ[area] D S := by
  filter_upwards [ae_punctured] with z hz
  have hP := (split_smooth hs he z hz).differentiableAt (by norm_num)
  have h : S =ᶠ[𝓝 z] (fun x => x * P x) :=
    ((continuous_normSq.tendsto z).eventually (gt_mem_nhds hz.2)).mono he
  have h' : D S z = D (fun x => x * P x) z := by
    unfold D W
    rw [h.fderiv_eq]
  rw [h']
  unfold D
  have hi : DifferentiableAt ℝ (fun x : ℂ => x) z := differentiableAt_id
  rw [w_mul (-I) hi hP, D_id, one_mul]

/-- The values assigned to derivatives at the puncture do not affect
strong measurability with respect to area on the full disk. -/
theorem split_meas {P : ℂ → ℂ} (hs : ∀ z ∈ DiskWeak.disk, ContDiffAt ℝ 2 P z) :
    AEStronglyMeasurable P area ∧ AEStronglyMeasurable (D P) area := by
  have h : area = volume.restrict DiskWeak.disk := by
    apply Measure.restrict_congr_set
    have hn : ∀ᵐ z ∂(volume : Measure ℂ), z ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [hn] with z hz
    exact propext ⟨fun h => ⟨hz,h⟩,fun h => h.2⟩
  have hm : MeasurableSet DiskWeak.disk := (measurableSet_singleton (0 : ℂ)).compl.inter
    (measurableSet_lt continuous_normSq.measurable measurable_const)
  have hp : ContinuousOn P DiskWeak.disk :=
    fun z hz => (hs z hz).continuousAt.continuousWithinAt
  have hd : ContinuousOn (D P) DiskWeak.disk :=
    fun z hz => (w_diff (-I) (hs z hz)).continuousAt.continuousWithinAt
  rw [h]
  exact ⟨hp.aestronglyMeasurable hm,hd.aestronglyMeasurable hm⟩

theorem D_center {S : ℂ → ℂ} (hs : ∀ z : ℂ, normSq z < 1 → ContDiffAt ℝ 2 S z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, normSq z ≤ 1/2 → ‖D S z - D S 0‖ ≤ C * ‖z‖ := by
  let K := closedBall (0 : ℂ) (3/4)
  have hK : ∀ z ∈ K, normSq z < 1 := by
    intro z hz
    have h : ‖z‖ ≤ 3/4 := by simpa using (mem_closedBall.mp hz)
    rw [normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]
  have hD : ∀ z ∈ K, ContDiffAt ℝ 1 (D S) z := by
    intro z hz
    have hd := (hs z (hK z hz)).fderiv_right (m := 1) (by norm_num)
    exact contDiffAt_const.mul ((hd.clm_apply contDiffAt_const).add
      (contDiffAt_const.mul (hd.clm_apply contDiffAt_const)))
  have hdd : ContinuousOn (fderiv ℝ (D S)) K := fun z hz =>
    ((hD z hz).fderiv_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : ℂ) (3/4)).exists_bound_of_continuousOn
    (f := fderiv ℝ (D S)) hdd
  have h0 : (0 : ℂ) ∈ K := mem_closedBall_self (by norm_num)
  refine ⟨C,(norm_nonneg _).trans (hC 0 h0),?_⟩
  intro z hz
  have hzK : z ∈ K := by
    rw [normSq_eq_norm_sq] at hz
    rw [mem_closedBall,dist_zero_right]
    nlinarith
  have h := (convex_closedBall (0 : ℂ) (3/4)).norm_image_sub_le_of_norm_fderiv_le
    (fun y hy => (hD y hy).differentiableAt le_rfl) hC h0 hzK
  simpa using h

private theorem inner_D_bound {z p t s a : ℂ} {B C : ℝ}
    (hz : z ≠ 0) (he : p + z * t = s)
    (hp : ‖p - a‖ ≤ B * ‖z‖) (hs : ‖s - a‖ ≤ C * ‖z‖) :
    normSq t ≤ (C+B)^2 := by
  have ht : ‖t‖ ≤ C+B := by
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hz)
    rw [← norm_mul, mul_comm ‖z‖, add_mul]
    rw [show z*t = (s-a)-(p-a) by rw [← he]; ring]
    exact (norm_sub_le _ _).trans (add_le_add hs hp)
  rw [normSq_eq_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) ht 2

private theorem outer_D_bound {z p t s : ℂ} (hz : 1/2 < normSq z) (he : p + z * t = s) :
    normSq t ≤ 4 * (normSq p + normSq s) := by
  have h : normSq (z*t) ≤ 2*normSq s + 2*normSq p := by
    rw [show z*t = s-p by rw [← he]; ring,
      normSq_eq_norm_sq,normSq_eq_norm_sq,normSq_eq_norm_sq]
    nlinarith [norm_sub_le s p,norm_nonneg (s-p),sq_nonneg (‖s‖ - ‖p‖)]
  rw [normSq_mul] at h
  nlinarith [mul_le_mul_of_nonneg_right hz.le (normSq_nonneg t)]

private theorem plus_bound {z p t s : ℂ} (hz : normSq z ≤ 1) (he : p + z * t = s) :
    normSq (2*z*p+z^2*t) ≤ 2*(normSq p + normSq s) := by
  rw [show 2*z*p + z^2*t = z*(p+s) by rw [← he]; ring, normSq_mul]
  apply le_trans (mul_le_of_le_one_left (normSq_nonneg _) hz)
  rw [normSq_eq_norm_sq,normSq_eq_norm_sq,normSq_eq_norm_sq]
  nlinarith [norm_add_le p s,norm_nonneg (p+s),sq_nonneg (‖p‖-‖s‖)]

private theorem disk_constants (c : ℝ) : Integrable (fun _ => c) area := by
  have hs : {z : ℂ | normSq z < 1} ⊆ closedBall (0:ℂ) 1 := by
    intro z hz
    change normSq z < 1 at hz
    rw [mem_closedBall,dist_zero_right]
    rw [normSq_eq_norm_sq] at hz
    nlinarith [norm_nonneg z]
  exact integrableOn_const.mpr (Or.inr ((measure_mono hs).trans_lt measure_closedBall_lt_top))

/-- Split the derivative estimate at radius 1/√2. The inner estimate uses
the two first-order remainders. On the outer annulus division by z is bounded. -/
theorem iX {S P : ℂ → ℂ}
    (hs : ∀ z : ℂ, normSq z < 1 → ContDiffAt ℝ 2 S z)
    (he : ∀ z : ℂ, normSq z < 1 → S z = z * P z)
    (hd : Db S 0 = 0) (hp : P 0 = D S 0)
    (ip : Integrable (fun z => normSq (P z)) area)
    (iD : Integrable (fun z => normSq (D S z)) area) :
    Integrable (fun z => normSq (2*z*P z+z^2*D P z)+normSq (D P z)) area := by
  obtain ⟨B,_,hB⟩ := split_center hs he hd hp
  obtain ⟨C,_,hC⟩ := D_center hs
  obtain ⟨hP,hD⟩ := split_meas (split_smooth hs he)
  apply ((disk_constants ((C+B)^2)).add ((ip.add iD).const_mul 6)).mono'
  · exact (continuous_normSq.comp_aestronglyMeasurable
      ((((continuous_const (y:=(2:ℂ))).mul continuous_id).aestronglyMeasurable.mul hP).add
        ((continuous_id.pow 2).aestronglyMeasurable.mul hD))).add
      (continuous_normSq.comp_aestronglyMeasurable hD)
  filter_upwards [ae_punctured,split_D hs he] with z hz h
  change P z + z * D P z = D S z at h
  rw [Real.norm_eq_abs,abs_of_nonneg (add_nonneg (normSq_nonneg _) (normSq_nonneg _))]
  simp only [Pi.add_apply]
  have hx := plus_bound hz.2.le h
  by_cases hc : normSq z ≤ 1/2
  · have hb := hB z hc
    rw [hp] at hb
    have ht := inner_D_bound hz.1 h hb (hC z hc)
    linarith [normSq_nonneg (P z),normSq_nonneg (D S z)]
  · linarith [outer_D_bound (lt_of_not_ge hc) h,sq_nonneg (C+B)]

/-- The unweighted L² assumption may be given on S itself. -/
theorem iP {S P : ℂ → ℂ}
    (hs : ∀ z : ℂ, normSq z < 1 → ContDiffAt ℝ 2 S z)
    (he : ∀ z : ℂ, normSq z < 1 → S z = z * P z)
    (hd : Db S 0 = 0) (hp : P 0 = D S 0)
    (iS : Integrable (fun z => normSq (S z)) area) :
    Integrable (fun z => normSq (P z)) area := by
  obtain ⟨B,hb,hB⟩ := split_center hs he hd hp
  have hP := (split_meas (split_smooth hs he)).1
  apply ((disk_constants ((B+‖P 0‖)^2)).add (iS.const_mul 2)).mono'
    (continuous_normSq.comp_aestronglyMeasurable hP)
  filter_upwards [ae_punctured] with z hz
  simp only [Pi.add_apply,Real.norm_eq_abs,abs_of_nonneg (normSq_nonneg _)]
  by_cases hc : normSq z ≤ 1/2
  · have hr : ‖z‖ ≤ 1 := by
      rw [normSq_eq_norm_sq] at hc
      nlinarith
    have hp' : ‖P z‖ ≤ B+‖P 0‖ := by
      have h := norm_add_le (P z - P 0) (P 0)
      rw [sub_add_cancel] at h
      apply le_trans h
      exact add_le_add ((hB z hc).trans (mul_le_of_le_one_right hb hr)) le_rfl
    rw [normSq_eq_norm_sq]
    exact (pow_le_pow_left₀ (norm_nonneg _) hp' 2).trans
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) (normSq_nonneg _)))
  · rw [he z hz.2,normSq_mul]
    nlinarith [mul_le_mul_of_nonneg_right (lt_of_not_ge hc).le (normSq_nonneg (P z)),
      sq_nonneg (B+‖P 0‖)]

end
end HotSpots.Derivative3



/-! A two-dimensional weighted Hardy estimate by a compactly supported
divergence. No trace of S on the boundary is used. -/
namespace HotSpots.Hardy3
open Complex MeasureTheory Filter Set Metric HotSpots.Wirtinger HotSpots.Transfer
open scoped ComplexConjugate ContDiff Topology ENNReal
noncomputable section

private theorem glue_mono : Monotone expNegInvGlue := by
  intro x y h
  by_cases hx : x ≤ 0
  · rw [expNegInvGlue.zero_of_nonpos hx]
    exact expNegInvGlue.nonneg _
  have hy := lt_of_lt_of_le (not_le.mp hx) h
  rw [expNegInvGlue, expNegInvGlue, if_neg hx, if_neg (not_le.mpr hy), Real.exp_le_exp]
  exact neg_le_neg (one_div_le_one_div_of_le (not_le.mp hx) h |>.trans_eq (one_div x) |>
    fun hh => (one_div y).symm.le.trans hh)

private def θ (x : ℝ) := Real.smoothTransition (x - 1)

private theorem θ_mono : Monotone θ := by
  intro x y h
  have hxy := sub_le_sub_right h 1
  have h1 := glue_mono hxy
  have h2 := glue_mono (sub_le_sub_left hxy 1)
  unfold θ Real.smoothTransition
  rw [div_le_div_iff₀ (Real.smoothTransition.pos_denom _) (Real.smoothTransition.pos_denom _)]
  have hm := mul_le_mul h1 h2 (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)
  linarith

private theorem θ_smooth : ContDiff ℝ 1 θ :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

private theorem θ_deriv (x : ℝ) : 0 ≤ deriv θ x := by
  have ht := (θ_smooth.differentiable le_rfl x).hasDerivAt.tendsto_slope_zero_right
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy' : 0 < y := hy
  exact mul_nonneg (inv_nonneg.mpr hy'.le)
    (sub_nonneg.mpr (θ_mono (le_add_of_nonneg_right hy'.le)))

private theorem d_smooth : ContDiff ℝ 1 Split.d := by
  unfold Split.d
  simp only [normSq_apply]
  exact contDiff_const.sub
    ((reCLM.contDiff.mul reCLM.contDiff).add (imCLM.contDiff.mul imCLM.contDiff))

private def χ (n : ℕ) (z : ℂ) : ℝ := θ (n * Split.d z)
private def ψ (n : ℕ) (z : ℂ) : ℂ := χ n z
private def ρ (n : ℕ) (z : ℂ) : ℝ := deriv θ (n * Split.d z) * n

private theorem ψ_smooth (n : ℕ) : ContDiff ℝ 1 (ψ n) :=
  ofRealCLM.contDiff.comp (θ_smooth.comp (contDiff_const.mul d_smooth))

private theorem ψ_deriv (n : ℕ) (z : ℂ) : Db (ψ n) z = (ρ n z : ℂ) * (-z) := by
  have hd := (d_smooth.differentiable le_rfl z).hasFDerivAt
  have hm : HasFDerivAt (fun y => n * Split.d y) ((n : ℝ) • fderiv ℝ Split.d z) z :=
    hd.const_mul (n : ℝ)
  have ht := (θ_smooth.differentiable le_rfl (n * Split.d z)).hasDerivAt
  have h1 := ofRealCLM.hasFDerivAt.comp z (ht.comp_hasFDerivAt z hm)
  have h2 := ofRealCLM.hasFDerivAt.comp z hd
  change HasFDerivAt (ψ n) _ z at h1
  change HasFDerivAt (fun y => (Split.d y : ℂ)) _ z at h2
  have he : W I (fun y => (Split.d y : ℂ)) z = -z := by
    rw [show (fun y => (Split.d y : ℂ)) = Wirtinger.d from funext fun y => (d_eq y).symm, Db_d]
  rw [← he]
  unfold Db W ρ
  rw [h1.fderiv, h2.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    ofRealCLM_apply, ofReal_mul]
  ring

private theorem ψ_out (n : ℕ) {z : ℂ} (h : ¬normSq z < 1) :
    ψ n =ᶠ[𝓝 z] fun _ => 0 := by
  have hd : Split.d z ≤ 0 := sub_nonpos.mpr (le_of_not_gt h)
  have hh : (n : ℝ) * Split.d z < 1 :=
    lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (by positivity) hd) zero_lt_one
  have hc : Continuous (fun y => (n : ℝ) * Split.d y) := continuous_const.mul d_smooth.continuous
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hh)] with y hy
  exact (ofReal_eq_zero.mpr (Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hy.le)))

private theorem ψ_sup (n : ℕ) : tsupport (ψ n) ⊆ {z | normSq z < 1} := by
  intro z hz
  by_contra h
  exact (not_mem_tsupport_iff_eventuallyEq.mpr (ψ_out n h)) hz

private theorem ψ_compact (n : ℕ) : HasCompactSupport (ψ n) := by
  apply (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset (isClosed_tsupport _)
  intro z hz
  have h : normSq z < 1 := ψ_sup n hz
  rw [normSq_eq_norm_sq] at h
  rw [mem_closedBall, dist_zero_right]
  nlinarith

private theorem χ_eventual {z : ℂ} (hz : normSq z < 1) :
    ∀ᶠ n in atTop, χ n z = 1 := by
  have hd : 0 < Split.d z := sub_pos.mpr hz
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hd
  filter_upwards [h.eventually (eventually_ge_atTop 2)] with n hn
  exact Real.smoothTransition.one_of_one_le (by linarith)

private def J (S : ℂ → ℂ) (n : ℕ) (z : ℂ) :=
  ψ n z * ((conj z * Wirtinger.d z) * (S z * conj (S z)))

variable {S P : ℂ → ℂ}
private theorem J_smooth (hs : ∀ z : ℂ, normSq z < 1 → ContDiffAt ℝ 2 S z)
    (n : ℕ) : ContDiff ℝ 1 (J S n) := by
  have hd : ContDiff ℝ 1 Wirtinger.d := contDiff_const.sub (contDiff_id.mul conjCLE.contDiff)
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : normSq z < 1
  · have h := (hs z hz).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
    exact (ψ_smooth n).contDiffAt.mul ((conjCLE.contDiff.contDiffAt.mul hd.contDiffAt).mul
      (h.mul (conjCLE.contDiff.contDiffAt.comp z h)))
  · apply (show ContDiffAt ℝ 1 (fun _ : ℂ => (0 : ℂ)) z from contDiffAt_const).congr_of_eventuallyEq
    filter_upwards [ψ_out n hz] with y hy
    rw [J, hy, zero_mul]

private theorem J_sup (S : ℂ → ℂ) (n : ℕ) : tsupport (J S n) ⊆ tsupport (ψ n) :=
  tsupport_mul_subset_left (f := ψ n)
    (g := fun z => (conj z * Wirtinger.d z) * (S z * conj (S z)))

private theorem J_integral (hs : ∀ z : ℂ, normSq z < 1 → ContDiffAt ℝ 2 S z)
    (n : ℕ) : Integrable (fun z => (Db (J S n) z).re) area ∧
    (∫ z, (Db (J S n) z).re ∂area) = 0 := by
  have h := J_smooth hs n
  have hc : HasCompactSupport (J S n) :=
    (ψ_compact n).of_isClosed_subset (isClosed_tsupport _) (J_sup S n)
  have ht : tsupport (Db (J S n)) ⊆ tsupport (J S n) := by
    refine closure_minimal ?_ (isClosed_tsupport _)
    intro z hz
    by_contra ha
    apply hz
    unfold Db W
    rw [(not_mem_tsupport_iff_eventuallyEq.mp ha).fderiv_eq]
    simp
  have hi : Integrable (Db (J S n)) volume := by
    have hd := h.continuous_fderiv le_rfl
    exact (continuous_const.mul ((hd.clm_apply continuous_const).add
      (continuous_const.mul (hd.clm_apply continuous_const)))).integrable_of_hasCompactSupport
        (hc.of_isClosed_subset (isClosed_tsupport _) ht)
  refine ⟨hi.re.restrict, ?_⟩
  change (∫ z, RCLike.re (Db (J S n) z) ∂area) = 0
  rw [area, setIntegral_eq_integral_of_forall_compl_eq_zero, integral_re hi,
    DiskWeak.integral_Db_zero h hc, map_zero]
  intro z hz
  have h' : z ∉ tsupport (Db (J S n)) := fun ha => hz (ψ_sup n (J_sup S n (ht ha)))
  rw [show Db (J S n) z = 0 from (not_mem_tsupport_iff_eventuallyEq.mp h').eq_of_nhds,
    map_zero]

private def cross (S : ℂ → ℂ) (z : ℂ) :=
  (conj z * Wirtinger.d z) * (Db S z * conj (S z) + S z * conj (D S z))

private theorem J_identity (n : ℕ) {z : ℂ} (hs : DifferentiableAt ℝ S z) :
    (Db (J S n) z).re =
      -(ρ n z * normSq z * Split.d z * normSq (S z)) +
      χ n z * ((Split.d z - normSq z) * normSq (S z) + (cross S z).re) := by
  have hψ := (ψ_smooth n).differentiable le_rfl z
  have hc : DifferentiableAt ℝ (fun y => conj y) z := conjCLE.hasFDerivAt.differentiableAt
  have hcS : DifferentiableAt ℝ (fun y => conj (S y)) z := conjCLE.hasFDerivAt.differentiableAt.comp z hs
  have hd := d_differentiable z
  have hp := ψ_deriv n z
  have hq := DiskWeak.Db_conj_fun hs
  have h : Db (J S n) z = -((ρ n z * normSq z * Split.d z * normSq (S z) : ℝ) : ℂ) +
      (χ n z : ℂ) * ((((Split.d z - normSq z) * normSq (S z) : ℝ) : ℂ) + cross S z) := by
    unfold J Db
    unfold Db at hp hq
    rw [w_mul I hψ ((hc.mul hd).mul (hs.mul hcS)), w_mul I (hc.mul hd) (hs.mul hcS),
      w_mul I hc hd, w_mul I hs hcS, Db_conj, Db_d, hp, hq]
    simp only [ofReal_mul, ofReal_sub, ψ, cross, Db, ← mul_conj]
    rw [show Wirtinger.d z = (Split.d z : ℂ) from d_eq z]
    ring
  simp only [h, add_re, neg_re, ofReal_re, mul_re, ofReal_im, zero_mul, sub_zero]

private theorem cross_bound (S : ℂ → ℂ) {z : ℂ} (hz : normSq z < 1) :
    (cross S z).re ≤ normSq (S z) / 4 +
      2 * (normSq (D S z) + Split.d z ^ 2 * normSq (Db S z)) := by
  have ha : 0 ≤ Split.d z := sub_nonneg.mpr hz.le
  have hb : ‖z‖ * Split.d z ≤ Split.d z := by
    apply mul_le_of_le_one_left ha
    rw [normSq_eq_norm_sq] at hz
    nlinarith
  have hd : ‖Wirtinger.d z‖ = Split.d z := by
    rw [show Wirtinger.d z = (Split.d z : ℂ) from d_eq z, norm_real, Real.norm_of_nonneg ha]
  have hf := norm_add_le (Db S z * conj (S z)) (S z * conj (D S z))
  rw [norm_mul, norm_mul, norm_conj, norm_conj] at hf
  refine (Complex.re_le_norm _).trans ?_
  rw [cross, norm_mul, norm_mul, norm_conj, hd]
  refine (mul_le_mul hb hf (norm_nonneg _) ha).trans ?_
  rw [normSq_eq_norm_sq, normSq_eq_norm_sq, normSq_eq_norm_sq]
  have h1 := mul_le_of_le_one_left (mul_nonneg (norm_nonneg (S z)) (norm_nonneg (D S z)))
    (show Split.d z ≤ 1 from sub_le_self _ (normSq_nonneg _))
  nlinarith only [h1, sq_nonneg (‖S z‖ - 4 * Split.d z * ‖Db S z‖),
    sq_nonneg (‖S z‖ - 4 * ‖D S z‖)]

private theorem core_bound (hs : ∀ z : ℂ, normSq z < 1 → ContDiffAt ℝ 2 S z) :
    ∃ C : ℝ, ∀ z : ℂ, normSq z ≤ 3/4 → normSq (S z) ≤ C^2 := by
  let K := closedBall (0 : ℂ) (9/10)
  have hc : ContinuousOn S K := by
    intro z hz
    have h : ‖z‖ ≤ 9/10 := by simpa using (mem_closedBall.mp hz)
    apply (hs z _).continuousAt.continuousWithinAt
    rw [normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : ℂ) (9/10)).exists_bound_of_continuousOn hc
  refine ⟨C, fun z hz => ?_⟩
  rw [normSq_eq_norm_sq]
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  apply hC
  rw [mem_closedBall, dist_zero_right]
  rw [normSq_eq_norm_sq] at hz
  nlinarith

private theorem flux_bound (n : ℕ) {z : ℂ} (hs : DifferentiableAt ℝ S z)
    (hz : normSq z < 1) {C : ℝ} (hC : normSq z ≤ 3/4 → normSq (S z) ≤ C^2) :
    χ n z * normSq (S z) ≤ 8*C^2 +
      8 * (normSq (D S z) + Split.d z^2 * normSq (Db S z)) - 4 * (Db (J S n) z).re := by
  have hρ : 0 ≤ ρ n z := mul_nonneg (θ_deriv _) (Nat.cast_nonneg _)
  have hn : 0 ≤ χ n z := Real.smoothTransition.nonneg _
  have hu : χ n z ≤ 1 := Real.smoothTransition.le_one _
  have hd : 0 ≤ Split.d z := sub_nonneg.mpr hz.le
  have hr := mul_nonneg (mul_nonneg (mul_nonneg hρ (normSq_nonneg z)) hd) (normSq_nonneg (S z))
  have h1 : (Split.d z - normSq z + 1/2) * normSq (S z) ≤ 2*C^2 := by
    by_cases hz' : normSq z ≤ 3/4
    · have hle : Split.d z - normSq z + 1/2 ≤ 2 := by unfold Split.d; linarith [normSq_nonneg z]
      exact mul_le_mul hle (hC hz') (normSq_nonneg _) (by norm_num)
    · apply le_trans _ (show (0 : ℝ) ≤ 2*C^2 by positivity)
      exact mul_nonpos_of_nonpos_of_nonneg (by unfold Split.d; linarith) (normSq_nonneg _)
  have hg := add_nonneg (normSq_nonneg (D S z)) (mul_nonneg (sq_nonneg (Split.d z))
    (normSq_nonneg (Db S z)))
  have he := mul_le_of_le_one_left hg hu
  have hh := (mul_le_mul_of_nonneg_left h1 hn).trans (mul_le_of_le_one_left (by positivity : 0 ≤ 2*C^2) hu)
  rw [J_identity n hs]
  linarith only [hr, he, hh, mul_le_mul_of_nonneg_left (cross_bound S hz) hn]

private theorem ae_disk : ∀ᵐ z ∂area, normSq z < 1 :=
  ae_restrict_mem (measurableSet_lt continuous_normSq.measurable
    (measurable_const (a := (1:ℝ))))

private theorem const_int (c : ℝ) : Integrable (fun _ => c) area := by
  apply integrableOn_const.mpr
  right
  refine (measure_mono (show {z : ℂ | normSq z < 1} ⊆ closedBall 0 1 from ?_)).trans_lt
    measure_closedBall_lt_top
  intro z hz
  change normSq z < 1 at hz
  rw [normSq_eq_norm_sq] at hz
  rw [mem_closedBall, dist_zero_right]
  nlinarith

private theorem uniform_int (hs : ∀ z : ℂ, normSq z < 1 → ContDiffAt ℝ 2 S z)
    (hd : Integrable (fun z => normSq (D S z)) area)
    (hb : Integrable (fun z => Split.d z^2 * normSq (Db S z)) area) :
    ∃ L : ℝ, ∀ n : ℕ, Integrable (fun z => χ n z * normSq (S z)) area ∧
      (∫ z, χ n z * normSq (S z) ∂area) ≤ L := by
  obtain ⟨C,hC⟩ := core_bound hs
  let g := fun z => 8*C^2 + 8 * (normSq (D S z) + Split.d z^2 * normSq (Db S z))
  have hgi : Integrable g area := (const_int _).add ((hd.add hb).const_mul 8)
  have hS : ContinuousOn S {z | normSq z < 1} := fun z hz =>
    (hs z hz).continuousAt.continuousWithinAt
  refine ⟨∫ z, g z ∂area, fun n => ?_⟩
  have hi := J_integral hs n
  have hχ : Continuous (χ n) :=
    θ_smooth.continuous.comp (continuous_const.mul d_smooth.continuous)
  have hmeas : AEStronglyMeasurable (fun z => χ n z * normSq (S z)) area :=
    (hχ.continuousOn.mul (continuous_normSq.comp_continuousOn hS)).aestronglyMeasurable
      (measurableSet_lt continuous_normSq.measurable measurable_const)
  have hu := hgi.sub (hi.1.const_mul 4)
  have hle : (fun z => χ n z * normSq (S z)) ≤ᵐ[area]
      (fun z => g z - 4 * (Db (J S n) z).re) := by
    filter_upwards [ae_disk] with z hz
    exact flux_bound n ((hs z hz).differentiableAt (by norm_num)) hz (hC z)
  have hi' : Integrable (fun z => χ n z * normSq (S z)) area := by
    refine hu.mono' hmeas ?_
    filter_upwards [hle] with z hz
    rw [Real.norm_of_nonneg (mul_nonneg (show 0 ≤ χ n z from Real.smoothTransition.nonneg _) (normSq_nonneg _))]
    exact hz
  refine ⟨hi', (integral_mono_ae hi' hu hle).trans_eq ?_⟩
  simp only [Pi.sub_apply]
  rw [integral_sub hgi (hi.1.const_mul 4), integral_const_mul, hi.2, mul_zero, sub_zero]

/-- The boundary flux of the decreasing radial cutoff has the favorable
sign. Fatou's lemma therefore removes it without an L² assumption on S. -/
theorem hardy (hs : ∀ z : ℂ, normSq z < 1 → ContDiffAt ℝ 2 S z)
    (hd : Integrable (fun z => normSq (D S z)) area)
    (hb : Integrable (fun z => Split.d z^2 * normSq (Db S z)) area) :
    Integrable (fun z => normSq (S z)) area := by
  obtain ⟨L,hL⟩ := uniform_int hs hd hb
  have hS : ContinuousOn S {z | normSq z < 1} := fun z hz =>
    (hs z hz).continuousAt.continuousWithinAt
  refine ⟨(continuous_normSq.comp_continuousOn hS).aestronglyMeasurable
    (measurableSet_lt continuous_normSq.measurable measurable_const), ?_⟩
  apply (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z => normSq_nonneg (S z))).mpr
  let f := fun (n : ℕ) (z : ℂ) => ENNReal.ofReal (χ n z * normSq (S z))
  have hm : ∀ n, AEMeasurable (f n) area := fun n =>
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      (hL n).1.aestronglyMeasurable.aemeasurable
  have hf : ∀ᵐ z ∂area, ENNReal.ofReal (normSq (S z)) =
      liminf (fun n => f n z) atTop := by
    filter_upwards [ae_disk] with z hz
    symm
    apply Tendsto.liminf_eq
    apply tendsto_const_nhds.congr'
    filter_upwards [χ_eventual hz] with n hn
    simp only [f, hn, one_mul]
  refine lt_of_le_of_lt ((lintegral_congr_ae hf).le.trans
    ((lintegral_liminf_le' hm).trans ?_)) (ENNReal.ofReal_lt_top (r := L))
  refine liminf_le_of_le (h := ?_)
  intro b h
  obtain ⟨n,hn⟩ := h.exists
  refine hn.trans ?_
  unfold f
  rw [← ofReal_integral_eq_lintegral_ofReal (hL n).1
    (ae_of_all _ fun z => mul_nonneg (show 0 ≤ χ n z from Real.smoothTransition.nonneg _) (normSq_nonneg _))]
  exact ENNReal.ofReal_le_ofReal (hL n).2

/-- The quotient P = S/z is bounded on a compact core and controlled
in square norm by 2|S|² on its complement. -/
theorem ip (hs : ∀ z : ℂ, normSq z < 1 → ContDiffAt ℝ 2 S z)
    (he : ∀ z : ℂ, normSq z < 1 → S z = z * P z)
    (hm : AEStronglyMeasurable P area)
    (hp : ∃ C : ℝ, ∀ z : ℂ, normSq z ≤ 1/2 → normSq (P z) ≤ C)
    (hd : Integrable (fun z => normSq (D S z)) area)
    (hb : Integrable (fun z => Split.d z^2 * normSq (Db S z)) area) :
    Integrable (fun z => normSq (P z)) area := by
  obtain ⟨C,hC⟩ := hp
  refine ((const_int |C|).add ((hardy hs hd hb).const_mul 2)).mono'
    (continuous_normSq.comp_aestronglyMeasurable hm) ?_
  filter_upwards [ae_disk] with z hz
  rw [Real.norm_of_nonneg (normSq_nonneg _)]
  change normSq (P z) ≤ |C| + 2 * normSq (S z)
  by_cases h : normSq z ≤ 1/2
  · linarith [hC z h, le_abs_self C, normSq_nonneg (S z)]
  rw [he z hz, normSq_mul]
  nlinarith [mul_le_mul_of_nonneg_right (le_of_not_ge h) (normSq_nonneg (P z)), abs_nonneg C]

theorem ip_center (hs : ∀ z : ℂ, normSq z < 1 → ContDiffAt ℝ 2 S z)
    (he : ∀ z : ℂ, normSq z < 1 → S z = z * P z)
    (hm : AEStronglyMeasurable P area)
    (hp : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, normSq z ≤ 1/2 → ‖P z - P 0‖ ≤ C * ‖z‖)
    (hd : Integrable (fun z => normSq (D S z)) area)
    (hb : Integrable (fun z => Split.d z^2 * normSq (Db S z)) area) :
    Integrable (fun z => normSq (P z)) area := by
  apply ip hs he hm _ hd hb
  obtain ⟨C,hC,h⟩ := hp
  refine ⟨(C + ‖P 0‖)^2, fun z hz => ?_⟩
  rw [normSq_eq_norm_sq]
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  have hz' : ‖z‖ ≤ 1 := by rw [normSq_eq_norm_sq] at hz; nlinarith
  linarith [norm_sub_norm_le (P z) (P 0), h z hz, mul_le_of_le_one_right hC hz']

/-- The energy of Db P supplied by the weighted solution suffices,
because the derivative of z P contributes only a factor z. -/
theorem db_integrable (hs : ∀ z : ℂ, normSq z < 1 → ContDiffAt ℝ 2 S z)
    (he : (fun z => z * Db P z) =ᵐ[area] Db S)
    (hb : Integrable (fun z => Split.d z^2 * normSq (Db P z)) area) :
    Integrable (fun z => Split.d z^2 * normSq (Db S z)) area := by
  have hc : ContinuousOn (Db S) {z | normSq z < 1} := fun z hz =>
    (w_diff I (hs z hz)).continuousAt.continuousWithinAt
  apply hb.mono' (((d_smooth.continuous.pow 2).continuousOn.mul
    (continuous_normSq.comp_continuousOn hc)).aestronglyMeasurable
      (measurableSet_lt continuous_normSq.measurable measurable_const))
  filter_upwards [he, ae_disk] with z hz hz'
  change z * Db P z = Db S z at hz
  rw [Function.comp_apply, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (normSq_nonneg _)), ← hz, normSq_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (normSq_nonneg _) hz'.le) (sq_nonneg _)

theorem ip_split (hs : ∀ z : ℂ, normSq z < 1 → ContDiffAt ℝ 2 S z)
    (he : ∀ z : ℂ, normSq z < 1 → S z = z * P z)
    (hm : AEStronglyMeasurable P area)
    (hp : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, normSq z ≤ 1/2 → ‖P z - P 0‖ ≤ C * ‖z‖)
    (hd : Integrable (fun z => normSq (D S z)) area)
    (hdb : (fun z => z * Db P z) =ᵐ[area] Db S)
    (hb : Integrable (fun z => Split.d z^2 * normSq (Db P z)) area) :
    Integrable (fun z => normSq (P z)) area :=
  ip_center hs he hm hp hd (db_integrable hs hdb hb)

end
end HotSpots.Hardy3



namespace HotSpots.Physical
open MeasureTheory Complex Set Metric Transfer Interior
open scoped Topology ComplexConjugate
noncomputable section

def B : Set ℂ := {z | ‖z‖ < 1}

theorem Bopen : IsOpen B := isOpen_lt continuous_norm continuous_const

theorem ball_eq : B = ball 0 1 := by ext; simp [B]

theorem sqB : {z : ℂ | normSq z < 1} = B := by
  ext z
  simp only [B, mem_setOf_eq, normSq_eq_norm_sq]
  constructor <;> intro h <;> nlinarith [norm_nonneg z]

theorem area_eq : area = volume.restrict B := by rw [area,sqB]

theorem memB : ∀ᵐ z ∂area, z ∈ B := by
  rw [area_eq]
  exact ae_restrict_mem Bopen.measurableSet

def mult (a : ℂ) : ℂ →L[ℝ] ℂ :=
  (((1 : ℂ →L[ℂ] ℂ).smulRight a).restrictScalars ℝ)

theorem mult_apply (a z : ℂ) : mult a z = z * a := rfl

theorem mult_det (a : ℂ) : (mult a).det = ‖a‖^2 := by
  change LinearMap.det (mult a).toLinearMap = _
  rw [← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two, Complex.sq_norm]
  simp only [LinearMap.toMatrix_apply, coe_basisOneI_repr, coe_basisOneI,
    ContinuousLinearMap.coe_coe, mult_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_mul, I_mul_re, I_mul_im, normSq_apply]
  ring

private theorem abv_sq (x : ℝ) : |x^2| = x^2 := abs_of_nonneg (sq_nonneg _)

theorem change {S : Set ℂ} {φ : ℂ → ℂ} (ho : IsOpen S)
    (hd : DifferentiableOn ℂ φ S) (hi : InjOn φ S) (f : ℂ → ℝ) :
    (∫ x in φ '' S, f x) = ∫ z in S, ‖deriv φ z‖^2 * f (φ z) := by
  have h : ∀ z ∈ S, HasFDerivWithinAt φ (mult (deriv φ z)) S z := fun z hz =>
    (((hd.differentiableAt (ho.mem_nhds hz)).hasDerivAt.hasFDerivAt).restrictScalars
      ℝ).hasFDerivWithinAt
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume ho.measurableSet h hi f]
  simp only [mult_det, abv_sq, smul_eq_mul]

theorem change_int {S : Set ℂ} {φ : ℂ → ℂ} (ho : IsOpen S)
    (hd : DifferentiableOn ℂ φ S) (hi : InjOn φ S) (f : ℂ → ℝ) :
    IntegrableOn f (φ '' S) ↔ IntegrableOn (fun z => ‖deriv φ z‖^2 * f (φ z)) S := by
  have h : ∀ z ∈ S, HasFDerivWithinAt φ (mult (deriv φ z)) S z := fun z hz =>
    (((hd.differentiableAt (ho.mem_nhds hz)).hasDerivAt.hasFDerivAt).restrictScalars
      ℝ).hasFDerivWithinAt
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume ho.measurableSet h hi f]
  simp only [mult_det, abv_sq, smul_eq_mul]

/-- A normalized interior chart. No extension to the boundary is included. -/
structure Chart (Ω : Set ℂ) (p : ℂ) where
  φ : ℂ → ℂ
  h : ℂ → ℂ
  onto : BijOn φ B Ω
  hol : DifferentiableOn ℂ φ B
  inverse : InvOn h φ B Ω
  holo : DifferentiableOn ℂ h Ω
  center : φ 0 = p

namespace Chart
variable {Ω : Set ℂ} {p : ℂ} (c : Chart Ω p)

def m (μ : ℝ) (z : ℂ) := μ / 4 * ‖deriv c.φ z‖^2

theorem image : c.φ '' B = Ω := c.onto.image_eq

theorem h_zero : c.h p = 0 := by
  have hh := c.inverse.1 (show (0:ℂ) ∈ B by simp [B])
  rwa [c.center] at hh

theorem pull (μ : ℝ) (f : ℂ → ℝ) :
    (∫ z, c.m μ z * f (c.φ z) ∂area) = μ / 4 * ∫ x in Ω, f x := by
  have e := change Bopen c.hol c.onto.injOn f
  rw [c.image] at e
  simp only [m, area_eq, mul_assoc, e, integral_const_mul]

theorem pull_integrable (μ : ℝ) {f : ℂ → ℝ} (hi : IntegrableOn f Ω) :
    Integrable (fun z => c.m μ z * f (c.φ z)) area := by
  have e := change_int Bopen c.hol c.onto.injOn f
  rw [c.image] at e
  simpa only [area_eq, m, mul_assoc] using (e.mp hi).integrable.const_mul (μ/4)

theorem pull_weighted (μ : ℝ) (u : ℂ → ℝ) :
    (∫ z, Split.d z ^ 2 * c.m μ z * density u (c.φ z) ∂area) =
     μ * (∫ x in Ω, weighted u c.h x) / 4 := by
  rw [show μ * (∫ x in Ω, weighted u c.h x) / 4 =
    μ / 4 * ∫ x in Ω, weighted u c.h x by ring, ← c.pull]
  apply integral_congr_ae
  filter_upwards [memB] with z hz
  unfold weighted Split.d
  rw [c.inverse.1 hz, normSq_eq_norm_sq]
  ring

theorem total (μ : ℝ) : (∫ z, c.m μ z ∂area) = μ / 4 * volume.real Ω := by
  simpa using c.pull μ (fun _ => 1)

end Chart
end
end HotSpots.Physical


namespace HotSpots.Physical
open MeasureTheory Complex Set Metric Transfer Interior Filter
open scoped Topology ComplexConjugate
noncomputable section

def rot (t : ℝ) (z : ℂ) := z * circleMap 0 1 t

theorem rot_norm (t : ℝ) (z : ℂ) : ‖rot t z‖ = ‖z‖ := by
  simp [rot, norm_mul, norm_circleMap_zero]

theorem rot_int (t : ℝ) {f : ℂ → ℝ} (hi : IntegrableOn f B) :
    IntegrableOn (fun z => f (rot t z)) B ∧
    (∫ z in B, f (rot t z)) = ∫ z in B, f z := by
  have hn : ‖circleMap 0 1 t‖ = 1 := by simp [norm_circleMap_zero]
  have hc : circleMap 0 1 t ≠ 0 := norm_ne_zero_iff.mp (hn.symm ▸ one_ne_zero : ‖circleMap 0 1 t‖ ≠ 0)
  have hd : ∀ z, HasDerivAt (rot t) (circleMap 0 1 t) z :=
    fun z => (hasDerivAt_id' z).mul_const _ |>.congr_deriv (one_mul _)
  have hh : DifferentiableOn ℂ (rot t) B := fun z _ => (hd z).differentiableAt.differentiableWithinAt
  have hinj : InjOn (rot t) B := fun _ _ _ _ he => mul_right_cancel₀ hc he
  have him : rot t '' B = B := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      change ‖rot t y‖ < 1
      rwa [rot_norm]
    · intro hz
      refine ⟨z / circleMap 0 1 t, ?_, div_mul_cancel₀ _ hc⟩
      change ‖z / circleMap 0 1 t‖ < 1
      rwa [norm_div, hn, div_one]
  have e := change Bopen hh hinj f
  have q := change_int Bopen hh hinj f
  simp only [him, fun z => (hd z).deriv, hn, one_pow, one_mul] at e q
  exact ⟨q.mp hi,e.symm⟩

def J : Set ℝ := Ioc 0 (2*Real.pi)

theorem angle_mass : volume.real J = 2 * Real.pi := by
  rw [J, Real.volume_real_Ioc, sub_zero, max_eq_left (by positivity)]

theorem circle_avg {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f B) {z : ℂ} (hz : z ∈ B) :
    (∫ t in J, f (rot t z)) = (2*Real.pi : ℝ) • f 0 := by
  have hm : MapsTo (fun w => z*w) (closedBall (0:ℂ) 1) B := by
    intro w hw
    change ‖z*w‖ < 1
    rw [norm_mul]
    rw [mem_closedBall, dist_zero_right] at hw
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hw) hz
  have h := (hf.comp ((differentiableOn_const z).mul differentiableOn_id) hm).circleIntegral_sub_inv_smul
    (show (0:ℂ) ∈ ball (0:ℂ) 1 by simp)
  have hh (t : ℝ) : circleMap 0 1 t * I * ((circleMap 0 1 t)⁻¹ * f (rot t z)) =
      I * f (rot t z) := by
    have hn : circleMap 0 1 t ≠ 0 := by
      intro he
      have h0 := norm_circleMap_zero 1 t
      simp [he] at h0
    rw [mul_comm _ I,mul_assoc, mul_inv_cancel_left₀ hn]
  simp only [circleIntegral,deriv_circleMap,sub_zero,smul_eq_mul, Function.comp_apply,id_eq,mul_zero] at h
  change (∫ t in (0:ℝ)..2*Real.pi, circleMap 0 1 t * I * ((circleMap 0 1 t)⁻¹ *
    f (rot t z))) = _ at h
  simp only [hh, integral_const_mul, intervalIntegral.integral_of_le
    (show (0:ℝ) ≤ 2*Real.pi by positivity)] at h
  apply mul_left_cancel₀ I_ne_zero
  rw [J,h,Complex.real_smul,Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

theorem circle_l2 {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f B) {z : ℂ} (hz : z ∈ B) :
    2*Real.pi*‖f 0‖^2 ≤ ∫ t in J, ‖f (rot t z)‖^2 := by
  have hc : Continuous (fun t => ‖f (rot t z)‖) := by
    apply Continuous.norm
    apply hf.continuousOn.comp_continuous
    · unfold rot
      fun_prop
    · intro t
      change ‖rot t z‖ < 1
      rwa [rot_norm]
  have h1 := hc.integrableOn_Icc (μ := volume) (a:=0) (b:=2 * Real.pi)
  have h2 := (hc.pow 2).integrableOn_Icc (μ := volume) (a:=0) (b:=2 * Real.pi)
  have hi : IntegrableOn (fun t => ‖f (rot t z)‖) J := h1.mono_set Ioc_subset_Icc_self
  have hi2 : IntegrableOn (fun t => ‖f (rot t z)‖^2) J := h2.mono_set Ioc_subset_Icc_self
  have hn := norm_integral_le_integral_norm (μ := volume.restrict J) (fun t => f (rot t z))
  rw [circle_avg hf hz, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2*Real.pi)] at hn
  have hj : IntegrableOn (fun _ : ℝ => ‖f 0‖^2) J := by
    exact integrableOn_const.mpr (Or.inr measure_Ioc_lt_top)
  have he : (∫ t in J, 2*‖f 0‖ * ‖f (rot t z)‖) ≤
      ∫ t in J, ‖f (rot t z)‖^2 + ‖f 0‖^2 :=
    integral_mono (hi.const_mul _) (hi2.add hj) (fun t => by
      dsimp only; nlinarith [sq_nonneg (‖f 0‖ - ‖f (rot t z)‖)])
  rw [integral_const_mul, integral_add hi2 hj, setIntegral_const, angle_mass, smul_eq_mul] at he
  linarith only [he, mul_le_mul_of_nonneg_left hn (norm_nonneg (f 0))]

theorem Bmass : volume.real B = Real.pi := by
  rw [ball_eq,Measure.real,Complex.volume_ball]
  simp [NNReal.coe_real_pi]

theorem disk_l2 {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f B)
    (hi : IntegrableOn (fun z => ‖f z‖^2) B) :
    Real.pi*‖f 0‖^2 ≤ ∫ z in B, ‖f z‖^2 := by
  let F := fun (t : ℝ) (z : ℂ) => ‖f (rot t z)‖^2
  have hc : ContinuousOn (Function.uncurry F) (J ×ˢ B) := by
    have hr : Continuous (fun x : ℝ × ℂ => rot x.1 x.2) := by unfold rot; fun_prop
    have hm : MapsTo (fun x : ℝ × ℂ => rot x.1 x.2) (J ×ˢ B) B := by
      intro x hx
      change ‖rot x.1 x.2‖ < 1
      rw [rot_norm]
      exact hx.2
    exact ((hf.continuousOn.comp hr.continuousOn hm).norm.pow 2)
  have hiF : Integrable (Function.uncurry F) ((volume.restrict J).prod (volume.restrict B)) := by
    apply (integrable_prod_iff (by
      rw [Measure.prod_restrict]
      exact hc.aestronglyMeasurable (measurableSet_Ioc.prod Bopen.measurableSet))).mpr
    constructor
    · exact .of_forall fun t => (rot_int t hi).1
    · have he : ∀ t, (∫ z in B, ‖Function.uncurry F (t,z)‖) = ∫ z in B, ‖f z‖^2 := by
        intro t
        simp only [Function.uncurry, F, Real.norm_eq_abs, abs_pow, abs_norm]
        exact (rot_int t hi).2
      simp only [he]
      exact integrableOn_const.mpr (Or.inr measure_Ioc_lt_top)
  have e := integral_integral_swap (f := F) hiF
  have hconst : ∀ t, (∫ z in B, F t z) = ∫ z in B, ‖f z‖^2 := fun t => (rot_int t hi).2
  simp only [hconst,setIntegral_const,angle_mass,smul_eq_mul] at e
  have lb : (∫ _z in B, 2*Real.pi*‖f 0‖^2) ≤ ∫ z in B, ∫ t in J, F t z := by
    apply integral_mono_ae (integrableOn_const.mpr (Or.inr (by rw [ball_eq]; exact measure_ball_lt_top)))
      hiF.integral_prod_right
    filter_upwards [ae_restrict_mem Bopen.measurableSet] with z hz
    exact circle_l2 hf hz
  rw [setIntegral_const, Bmass,smul_eq_mul, ← e] at lb
  apply le_of_mul_le_mul_left _ (show 0 < 2*Real.pi by positivity)
  linarith only [lb]

end
end HotSpots.Physical



namespace HotSpots.Physical
open MeasureTheory Complex Set Metric Transfer Interior Filter
open scoped Topology ComplexConjugate
noncomputable section

def shift (a z : ℂ) := (z+a)/(1+conj a*z)

theorem shift_identity (a z : ℂ) :
    normSq (1+conj a*z) - normSq (z+a) = (1 - normSq a)*(1 - normSq z) := by
  simp [normSq_apply]
  ring

theorem normSq_small {z : ℂ} (hz : z ∈ B) : normSq z < 1 := by
  change z ∈ {z : ℂ | normSq z < 1}
  rwa [sqB]

theorem shift_gap {a z : ℂ} (ha : a ∈ B) (hz : z ∈ B) :
    normSq (z+a) < normSq (1+conj a*z) :=
  sub_pos.mp ((shift_identity a z).symm ▸ mul_pos (sub_pos.mpr (normSq_small ha))
    (sub_pos.mpr (normSq_small hz)) : 0 < normSq (1+conj a*z) - normSq (z+a))

theorem denom {a z : ℂ} (ha : a ∈ B) (hz : z ∈ B) : 1+conj a*z ≠ 0 :=
  normSq_pos.mp ((normSq_nonneg _).trans_lt (shift_gap ha hz))

theorem shift_maps {a : ℂ} (ha : a ∈ B) : MapsTo (shift a) B B := by
  intro z hz
  rw [← sqB]
  change normSq ((z+a)/(1+conj a*z)) < 1
  rw [normSq_div, div_lt_one (normSq_pos.mpr (denom ha hz))]
  exact shift_gap ha hz

theorem shift_inj {a : ℂ} (ha : a ∈ B) : InjOn (shift a) B := by
  intro x hx y hy he
  have h := (div_eq_div_iff (denom ha hx) (denom ha hy)).mp he
  have h1 : 1 - a * conj a ≠ 0 := by
    rw [mul_conj]
    exact_mod_cast (sub_pos.mpr (normSq_small ha)).ne'
  apply mul_left_cancel₀ h1
  linear_combination h

theorem shift_hol {a : ℂ} (ha : a ∈ B) : DifferentiableOn ℂ (shift a) B :=
  (differentiableOn_id.add_const a).div
    ((differentiableOn_id.const_mul (conj a)).const_add 1) (fun _ hz => denom ha hz)

theorem shift_center (a : ℂ) : shift a 0 = a := by simp [shift]

theorem shift_deriv (a : ℂ) : deriv (shift a) 0 = (Split.d a : ℂ) := by
  have h := ((hasDerivAt_id' (0:ℂ)).add_const a).div
    (((hasDerivAt_id' (0:ℂ)).const_mul (conj a)).const_add 1) (by simp)
  simpa [shift, Split.d, mul_conj] using h.deriv

theorem chart_area {Ω : Set ℂ} {φ : ℂ → ℂ} (hd : DifferentiableOn ℂ φ B)
    (hi : InjOn φ B) (hm : MapsTo φ B Ω) (ha : volume Ω ≠ ⊤) :
    Real.pi * ‖deriv φ 0‖^2 ≤ volume.real Ω := by
  have hv := (measure_mono hm.image_subset).trans_lt (lt_top_iff_ne_top.mpr ha)
  have hc := (change_int Bopen hd hi (fun _ => 1)).mp
    (integrableOn_const.mpr (Or.inr hv))
  simp only [mul_one] at hc
  have lb := disk_l2 (hd.deriv Bopen) hc
  have e := change Bopen hd hi (fun _ => 1)
  simp only [mul_one,setIntegral_const,smul_eq_mul] at e
  rw [← e] at lb
  exact lb.trans (measureReal_mono hm.image_subset ha)

theorem Chart.derivative_bound {Ω : Set ℂ} {p : ℂ} (c : Chart Ω p) (ha : volume Ω ≠ ⊤)
    {z : ℂ} (hz : z ∈ B) : Real.pi * Split.d z ^ 2 * ‖deriv c.φ z‖^2 ≤ volume.real Ω := by
  have hd := shift_hol hz
  have he := chart_area (c.hol.comp hd (shift_maps hz)) (c.onto.injOn.comp
    (shift_inj hz) (shift_maps hz)) (c.onto.mapsTo.comp (shift_maps hz)) ha
  have h0 : (0:ℂ) ∈ B := by simp [B]
  have hs := hd.differentiableAt (Bopen.mem_nhds h0)
  have hp := c.hol.differentiableAt (Bopen.mem_nhds (shift_maps hz h0))
  rw [deriv_comp 0 hp hs, shift_center, shift_deriv, norm_mul, mul_pow, norm_real,
    Real.norm_eq_abs, sq_abs] at he
  linarith only [he]

theorem Chart.cap {Ω : Set ℂ} {p : ℂ} (c : Chart Ω p) (ha : volume Ω ≠ ⊤)
    {μ : ℝ} (hμ : 0 < μ) (hs : μ * volume.real Ω ≤ 112/33 * Real.pi)
    {z : ℂ} (hz : z ∈ B) : Split.d z ^ 2 * c.m μ z ≤ 28/33 := by
  apply le_of_mul_le_mul_left _ Real.pi_pos
  unfold m
  linarith only [hs,mul_le_mul_of_nonneg_left (c.derivative_bound ha hz) hμ.le]

end
end HotSpots.Physical



namespace HotSpots.Physical
open MeasureTheory Complex Set Metric Transfer Interior Filter
open scoped Topology ComplexConjugate
noncomputable section

def force (m : ℂ → ℝ) (F : ℂ → ℂ) (z : ℂ) := -(m z : ℂ) * F z

def loadSq (g : ℂ → ℂ) (z : ℂ) := Split.w z * ‖Wirtinger.d z * g z‖^2

theorem load_formula (g : ℂ → ℂ) (z : ℂ) :
    loadSq g z = Split.d z ^ 2 / normSq z * (Split.d z ^ 2 * ‖g z‖^2) := by
  simp only [loadSq, Split.w, Wirtinger.d_eq, norm_mul, norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs, Split.d]

theorem force_norm (m : ℂ → ℝ) (F : ℂ → ℂ) (z : ℂ) :
    ‖force m F z‖^2 = m z ^ 2 * normSq (F z) := by
  simp only [force, norm_mul, norm_neg, norm_real, Real.norm_eq_abs, mul_pow,
    sq_abs, normSq_eq_norm_sq]

theorem load_integrable {m : ℂ → ℝ} {F : ℂ → ℂ}
    (hcap : ∀ z ∈ B, Split.d z ^ 2 * m z ≤ 28/33)
    (hm : ∀ z ∈ B, 0 ≤ m z) (hi : Integrable (fun z => m z * normSq (F z)) area)
    (hc : ContinuousOn (force m F) B) (h0 : force m F 0 = 0)
    (hd : DifferentiableAt ℝ (force m F) 0) : Integrable (loadSq (force m F)) area := by
  obtain ⟨C,hC,hl⟩ := hd.isBigO_sub.exists_pos
  obtain ⟨r,hr,hrc⟩ := Metric.eventually_nhds_iff.mp hl.bound
  have hj : Integrable (fun _ : ℂ => C^2) area := by
    rw [area_eq,ball_eq]
    exact integrableOn_const.mpr (Or.inr measure_ball_lt_top)
  apply (hj.add (hi.const_mul (r^2)⁻¹)).mono'
  · rw [area_eq]
    have ht : Continuous Wirtinger.d := continuous_iff_continuousAt.mpr
      (fun z => (Wirtinger.d_differentiable z).continuousAt)
    have hw : Measurable Split.w :=
      ((measurable_const.sub continuous_normSq.measurable).pow_const 2).div continuous_normSq.measurable
    exact hw.aestronglyMeasurable.mul
      (((ht.continuousOn.mul hc).norm.pow 2).aestronglyMeasurable Bopen.measurableSet)
  filter_upwards [memB] with z hz
  have hq : 0 ≤ Split.d z ^ 2 := sq_nonneg _
  have hq' : Split.d z ^ 2 ≤ 1 := by
    unfold Split.d
    nlinarith [normSq_small hz, normSq_nonneg z]
  have hnm := normSq_nonneg z
  have hn := hm z hz
  have hn' := normSq_nonneg (F z)
  simp only [load_formula,Real.norm_eq_abs,Pi.add_apply,abs_of_nonneg
    (mul_nonneg (div_nonneg hq hnm) (mul_nonneg hq (sq_nonneg _)))]
  by_cases hy : ‖z‖ < r
  · have h := hrc (show dist z 0 < r by rwa [dist_zero_right])
    simp only [h0, sub_zero] at h
    have hl' := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [mul_pow, Complex.sq_norm z] at hl'
    apply le_add_of_le_of_nonneg _ (by positivity)
    rcases hnm.eq_or_lt with he|he
    · rw [← he,div_zero,zero_mul]
      exact sq_nonneg _
    rw [div_mul_eq_mul_div, div_le_iff₀ he, ← mul_assoc]
    exact (mul_le_of_le_one_left (sq_nonneg _) (mul_le_one₀ hq' hq hq')).trans hl'
  · have hr' : r^2 ≤ normSq z := by
      rw [normSq_eq_norm_sq]
      exact pow_le_pow_left₀ hr.le (le_of_not_gt hy) 2
    have hp := lt_of_lt_of_le (by positivity : 0 < r^2) hr'
    apply le_add_of_nonneg_of_le (sq_nonneg _)
    rw [force_norm,div_mul_eq_mul_div]
    calc
      _ = (normSq z)⁻¹ * ((Split.d z ^ 2 * (Split.d z ^ 2 * m z)) *
          (m z * normSq (F z))) := by ring
      _ ≤ (normSq z)⁻¹ * (m z * normSq (F z)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity)
          (mul_le_one₀ hq' (by positivity) ((hcap z hz).trans (by norm_num)))) (by positivity)
      _ ≤ _ := by
        have hle := one_div_le_one_div_of_le (by positivity) hr'
        simp only [one_div] at hle
        exact mul_le_mul_of_nonneg_right hle (by positivity)

theorem good_of_load {g : ℂ → ℂ} (hc : ContinuousOn g B) (hi : Integrable (loadSq g) area) :
    Good g := by
  let w : ℂ → NNReal := fun z => (Split.w z).toNNReal
  have hw : Measurable w := (((measurable_const.sub continuous_normSq.measurable).pow_const 2).div
    continuous_normSq.measurable).real_toNNReal
  have he : MeasurableSet DiskWeak.disk := (measurableSet_singleton (0 : ℂ)).compl.inter
    (measurableSet_lt continuous_normSq.measurable measurable_const)
  have hsub : DiskWeak.disk ⊆ B := by
    rw [← sqB]
    exact fun _ hz => hz.2
  have ht : Continuous Wirtinger.d := continuous_iff_continuousAt.mpr
    (fun z => (Wirtinger.d_differentiable z).continuousAt)
  have hm : AEStronglyMeasurable (fun z => Wirtinger.d z * g z) DiskWeak.μ :=
    ((ht.continuousOn.mul (hc.mono hsub)).aestronglyMeasurable he)
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  rw [DiskWeak.μ, restrict_withDensity he]
  change Integrable _ ((volume.restrict DiskWeak.disk).withDensity (fun z => (w z : ENNReal)))
  apply (integrable_withDensity_iff_integrable_coe_smul₀ hw.aemeasurable).mpr
  rw [area_eq] at hi
  refine (hi.mono_measure (Measure.restrict_mono hsub le_rfl)).congr ?_
  refine Eventually.of_forall fun z => ?_
  have hp : 0 ≤ Split.w z := div_nonneg (sq_nonneg _) (normSq_nonneg _)
  simp only [loadSq,w,Real.coe_toNNReal _ hp,smul_eq_mul]

theorem rhs_integrable {m : ℂ → ℝ} {P Q F : ℂ → ℂ} (h : ∀ z ∈ B, F z = Split.U z (P z) (Q z))
    (hi : Integrable (loadSq (force m F)) area) :
    Integrable (fun z => Split.rhs z (P z) (Q z) (m z)) area := by
  refine (hi.div_const 2).congr ?_
  filter_upwards [memB] with z hz
  simp only [load_formula, force_norm, h z hz, Split.rhs, Split.w]
  ring

end
end HotSpots.Physical




namespace HotSpots.Physical
open MeasureTheory Complex Set Metric Transfer Interior Filter
open scoped Topology ComplexConjugate
noncomputable section

open InnerProductSpace
open scoped InnerProductSpace

def turn (u : ℂ → ℝ) (x : ℂ) :=
  I * ((fderiv ℝ u x 1 : ℂ) + (fderiv ℝ u x I : ℂ) * I)

theorem turn_norm (u : ℂ → ℝ) (x : ℂ) : ‖turn u x‖ = ‖fderiv ℝ u x‖ := by
  let a := (toDual ℝ ℂ).symm (fderiv ℝ u x)
  have he (v : ℂ) : (v * conj a).re = fderiv ℝ u x v :=
    toDual_symm_apply (𝕜 := ℝ) (E := ℂ) (x:=v) (y:=fderiv ℝ u x)
  have h1 := he 1
  have h2 := he I
  simp only [one_mul,conj_re,I_mul_re,conj_im,neg_neg] at h1 h2
  rw [turn, norm_mul,norm_I,one_mul,← h1,← h2,re_add_im]
  exact (toDual ℝ ℂ).symm.norm_map (fderiv ℝ u x)

def lap (u : ℂ → ℝ) (x : ℂ) :=
  fderiv ℝ (fderiv ℝ u) x 1 1 + fderiv ℝ (fderiv ℝ u) x I I

theorem turn_diff {u : ℂ → ℝ} {x : ℂ} (hu : ContDiffAt ℝ 2 u x) :
    DifferentiableAt ℝ (turn u) x ∧
    Wirtinger.D (turn u) x = I/2 * (lap u x : ℂ) := by
  have h : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m:=1) (by norm_num)).differentiableAt (by simp)
  have h1 (v : ℂ) := ofRealCLM.hasFDerivAt.comp x
    (h.hasFDerivAt.clm_apply (hasFDerivAt_const v x))
  have hd := ((h1 1).add ((h1 I).mul_const I)).const_mul I
  have hs : IsSymmSndFDerivAt ℝ u x := hu.isSymmSndFDerivAt (by simp [minSmoothness])
  refine ⟨hd.differentiableAt,?_⟩
  simp only [Function.comp_def,Complex.ofRealCLM_apply] at hd
  unfold Wirtinger.D Wirtinger.W turn lap
  rw [hd.fderiv]
  simp [hs I 1]
  ring_nf
  rw [show I^3 = -I by rw [pow_succ,I_sq,neg_one_mul]]
  ring

theorem D_comp {W φ : ℂ → ℂ} {z : ℂ} (hw : DifferentiableAt ℝ W (φ z))
    (hp : DifferentiableAt ℂ φ z) :
    Wirtinger.D (W ∘ φ) z = Wirtinger.D W (φ z) * deriv φ z := by
  have h := hw.hasFDerivAt.comp z (hp.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  have h1 (x : ℂ) : fderiv ℝ W (φ z) x = (x.re : ℂ)*fderiv ℝ W (φ z) 1 +
      (x.im : ℂ)*fderiv ℝ W (φ z) I := by
    have e : x = x.re • (1:ℂ) + x.im • I := by simp [Complex.real_smul]
    conv => lhs; rw [e,map_add,map_smul,map_smul]
    simp only [Complex.real_smul]
  unfold Wirtinger.D Wirtinger.W
  rw [h.fderiv]
  change (2:ℂ)⁻¹ * (fderiv ℝ W (φ z) (1*deriv φ z) +
    -I * fderiv ℝ W (φ z) (I*deriv φ z)) = _
  rw [one_mul, h1 (deriv φ z),h1 (I*deriv φ z),I_mul_re,I_mul_im,ofReal_neg]
  conv => rhs; rhs; rw [← Complex.re_add_im (deriv φ z)]
  ring_nf
  rw [I_sq]
  ring

end
end HotSpots.Physical



namespace HotSpots.Physical
open MeasureTheory Complex Set Metric Transfer Interior Filter
open scoped Topology ComplexConjugate
noncomputable section

open Wave3 Wirtinger
open scoped InnerProductSpace ContDiff

/-- Interior representative and normalization of a mode. The area bound
is the domain estimate in Section 2, stated separately below. -/
structure Mode (Ω : Set ℂ) (u : ℂ → ℝ) (μ : ℝ) : Prop where
  op : IsOpen Ω
  fin : volume Ω ≠ ⊤
  pos : 0 < μ
  smooth : ContDiffOn ℝ 2 u Ω
  helm : ∀ x ∈ Ω, lap u x = - μ * u x
  pos2 : 0 < ∫ x in Ω, (u x)^2
  en : (∫ x in Ω, density u x) = μ * ∫ x in Ω, (u x)^2

namespace Chart
variable {Ω : Set ℂ} {p : ℂ} {μ : ℝ} {u : ℂ → ℝ} (c : Chart Ω p)

def F (u : ℂ → ℝ) := turn u ∘ c.φ
def residual (u : ℂ → ℝ) (μ : ℝ) (z : ℂ) :=
  c.F u z - turn u p * wave μ c.φ p z
def source (u : ℂ → ℝ) (μ : ℝ) := force (c.m μ) (c.residual u μ)

theorem vanishes (u : ℂ → ℝ) (μ : ℝ) : c.residual u μ 0 = 0 := by
  simp [residual,F,wave,c.center]

theorem hol_at {z : ℂ} (hz : z ∈ B) : DifferentiableAt ℂ c.φ z :=
  c.hol.differentiableAt (Bopen.mem_nhds hz)

theorem F_formula (a : Mode Ω u μ) {z : ℂ} (hz : z ∈ B) :
    DifferentiableAt ℝ (c.F u) z ∧
    D (c.F u) z = I/2 * ((-μ*u (c.φ z) : ℝ) : ℂ) * deriv c.φ z := by
  have hx := c.onto.mapsTo hz
  obtain ⟨hd,he⟩ := turn_diff (a.smooth.contDiffAt (a.op.mem_nhds hx))
  refine ⟨hd.comp z ((c.hol_at hz).restrictScalars ℝ), ?_⟩
  rw [F,D_comp hd (c.hol_at hz), he,a.helm _ hx]

theorem F_norm (a : Mode Ω u μ) {z : ℂ} (hz : z ∈ B) :
    normSq (D (c.F u) z) = c.m μ z * (μ * u (c.φ z)^2) := by
  rw [(c.F_formula a hz).2,normSq_mul,normSq_mul,normSq_div,normSq_I,
    normSq_ofReal,normSq_eq_norm_sq,normSq_eq_norm_sq,m]
  norm_num
  ring

theorem int_m (a : Mode Ω u μ) : Integrable (c.m μ) area := by
  simpa using c.pull_integrable μ (f:=fun _ => 1)
    (integrableOn_const.mpr (Or.inr (lt_top_iff_ne_top.mpr a.fin)))

theorem m_nonneg (hμ : 0 < μ) (z : ℂ) : 0 ≤ c.m μ z := by unfold m; positivity

theorem m_diff (μ : ℝ) {z : ℂ} (hz : z ∈ B) : DifferentiableAt ℝ (c.m μ) z := by
  have h := ((c.hol.deriv Bopen).differentiableAt (Bopen.mem_nhds hz)).restrictScalars ℝ
  have hr := reCLM.differentiableAt.comp z h
  have hi := imCLM.differentiableAt.comp z h
  simp only [Function.comp_def,reCLM_apply,imCLM_apply] at hr hi
  unfold m
  simp only [Complex.sq_norm,normSq_apply]
  exact ((hr.mul hr).add (hi.mul hi)).const_mul _

theorem res_diff (a : Mode Ω u μ) {z : ℂ} (hz : z ∈ B) :
    DifferentiableAt ℝ (c.residual u μ) z :=
  (c.F_formula a hz).1.sub ((wave_diff (c.hol_at hz) μ p).const_mul _)

theorem source_diff (a : Mode Ω u μ) {z : ℂ} (hz : z ∈ B) :
    DifferentiableAt ℝ (c.source u μ) z :=
  (ofRealCLM.differentiableAt.comp z (c.m_diff μ hz)).neg.mul (c.res_diff a hz)

theorem res_D (a : Mode Ω u μ) {z : ℂ} (hz : z ∈ B) :
    D (c.residual u μ) z = D (c.F u) z - turn u p * dwave μ c.φ p z := by
  have hw := wave_diff (c.hol_at hz) μ p
  unfold residual D
  rw [w_sub _ (c.F_formula a hz).1 (hw.const_mul _),
    w_mul _ (differentiableAt_const _) hw,w_const,zero_mul,zero_add]
  rw [← wave_derivative (c.hol_at hz)]
  rfl

theorem ae_nn (hμ : 0 < μ) : ∀ᵐ z ∂area, 0 ≤ c.m μ z :=
  Eventually.of_forall (c.m_nonneg hμ)

theorem res_mass (a : Mode Ω u μ) :
    Integrable (fun z => c.m μ z * normSq (c.residual u μ z)) area := by
  have he : IntegrableOn (density u) Ω := by
    by_contra hn
    have hp := mul_pos a.pos a.pos2
    rw [← a.en,integral_undef hn] at hp
    exact lt_irrefl _ hp
  have hi := c.pull_integrable μ he
  have hj := c.int_m a
  have hc : ContinuousOn (c.residual u μ) B :=
    fun _ hz => (c.res_diff a hz).continuousAt.continuousWithinAt
  have hme : AEStronglyMeasurable (fun z => normSq (c.residual u μ z)) area := by
    rw [area_eq]
    exact (continuous_normSq.comp_continuousOn hc).aestronglyMeasurable Bopen.measurableSet
  refine ((hi.const_mul 2).add (hj.const_mul (2*‖turn u p‖^2))).mono' (hj.1.mul hme) ?_
  filter_upwards [c.ae_nn a.pos] with z hz
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hz (normSq_nonneg _))]
  have h := norm_sub_le (c.F u z) (turn u p * wave μ c.φ p z)
  rw [norm_mul,wave_norm,mul_one] at h
  have he' := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [show c.F u z = turn u (c.φ z) from rfl,turn_norm] at he'
  have hb : normSq (c.residual u μ z) ≤ 2*density u (c.φ z) + 2*‖turn u p‖^2 := by
    rw [normSq_eq_norm_sq,residual,F,Function.comp_apply,density]
    nlinarith [sq_nonneg (‖fderiv ℝ u (c.φ z)‖ - ‖turn u p‖)]
  simp only [Pi.add_apply]
  linarith only [mul_le_mul_of_nonneg_left hb hz]

theorem load_int (a : Mode Ω u μ) (hs : μ * volume.real Ω ≤ 112/33 * Real.pi) :
    Integrable (loadSq (c.source u μ)) area := by
  apply load_integrable (fun _ hz => c.cap a.fin a.pos hs hz)
    (fun _ _ => c.m_nonneg a.pos _) (c.res_mass a)
  · exact fun _ hz => (c.source_diff a hz).continuousAt.continuousWithinAt
  · simp [force,c.vanishes]
  · exact c.source_diff a (by simp [B])

theorem source_good (a : Mode Ω u μ) (hs : μ * volume.real Ω ≤ 112/33 * Real.pi) :
    Good (c.source u μ) :=
  good_of_load (fun _ hz => (c.source_diff a hz).continuousAt.continuousWithinAt)
    (c.load_int a hs)

theorem imode (a : Mode Ω u μ) :
    Integrable (fun z => normSq (D (c.F u) z)) area := by
  have h : IntegrableOn (fun x => (u x)^2) Ω :=
    by_contra fun hn => a.pos2.ne' (integral_undef hn)
  exact (c.pull_integrable μ (h.integrable.const_mul μ)).congr
    (memB.mono fun _ hz => (c.F_norm a hz).symm)

theorem deriv_int (a : Mode Ω u μ) :
    Integrable (fun z => normSq (D (c.residual u μ) z)) area := by
  have h1 := c.imode a
  have h2 := c.int_m a
  have hd : ContinuousOn (D (c.F u)) B := by
    have hh : ContinuousOn (fun z => I/2 * ((-μ*u (c.φ z) : ℝ) : ℂ) * deriv c.φ z) B :=
      (continuousOn_const.mul (continuous_ofReal.comp_continuousOn
        (continuousOn_const.mul (a.smooth.continuousOn.comp c.hol.continuousOn
          c.onto.mapsTo)))).mul (c.hol.deriv Bopen).continuousOn
    exact hh.congr fun _ hz => (c.F_formula a hz).2
  have hw : ContinuousOn (dwave μ c.φ p) B :=
    ((continuousOn_const.mul (c.hol.deriv Bopen).continuousOn).mul continuousOn_const).mul
      (fun _ hz => (wave_diff (c.hol_at hz) μ p).continuousAt.continuousWithinAt)
  have hc : ContinuousOn (D (c.residual u μ)) B :=
    (hd.sub (continuousOn_const.mul hw)).congr (fun _ hz => c.res_D a hz)
  refine ((h1.const_mul 2).add (h2.const_mul (2*‖turn u p‖^2))).mono' ?_ ?_
  · rw [area_eq]
    exact (continuous_normSq.comp_continuousOn hc).aestronglyMeasurable Bopen.measurableSet
  filter_upwards [memB] with z hz
  rw [Real.norm_eq_abs,abs_of_nonneg (normSq_nonneg _), c.res_D a hz]
  have h := pow_le_pow_left₀ (norm_nonneg _)
    (norm_sub_le (D (c.F u) z) (turn u p * dwave μ c.φ p z)) 2
  have hq := sq_nonneg (‖D (c.F u) z‖ - ‖turn u p * dwave μ c.φ p z‖)
  have he : ‖turn u p * dwave μ c.φ p z‖^2 = ‖turn u p‖^2 * c.m μ z := by
    rw [norm_mul,mul_pow,dwave_nsq a.pos]; rfl
  simp only [normSq_eq_norm_sq,Pi.add_apply]
  nlinarith only [he,h,hq]

end Chart
end
end HotSpots.Physical



namespace HotSpots.Physical
open MeasureTheory Complex Set Metric Transfer Interior Filter
open scoped Topology ComplexConjugate
noncomputable section

open Flux Flux.Plane
open Wave3 (diskNorm Vec)

def both {A : Type*} (f : Fin 2 → A → ℝ) (x : A) := f 0 x ^ 2 + f 1 x ^ 2

/-- Distributional tests and pointwise pullback identities for the two
restored fields. All energies of the pullbacks are derived by change of
variables. The conditions here are on the fields before integration. -/
structure Traces {Ω : Set ℂ} {p : ℂ} (c : Chart Ω p) (μ : ℝ) (Y Z : ℂ → Vec) where
  y : Fin 2 → Field (volume.restrict Ω)
  v : Fin 2 → Scalar (volume.restrict Ω)
  w : Fin 2 → Scalar (volume.restrict Ω)
  div : ∀ i, WeakDiv (zeroGraph Ω (volume.restrict Ω)) (y i) (v i)
  curl : ∀ i, WeakCurl (fullGraph Ω (volume.restrict Ω))
    (rotate (volume.restrict Ω)) (y i) (w i)
  val : ∀ i, ∀ᵐ z ∂area, Y z i = Wave3.weight (c.m μ) z * y i (c.φ z)
  der : ∀ i, ∀ᵐ z ∂area, 2 * Z z i =
    deriv c.φ z * ((v i (c.φ z) : ℂ) + (w i (c.φ z) : ℂ) * I)

theorem vecNorm (v : Vec) : ‖v‖^2 = ‖v 0‖^2 + ‖v 1‖^2 := by
  rw [show v = Wave3.vec (v 0) (v 1) by ext i; fin_cases i <;> rfl, Wave3.vec_nsq]
  simp only [normSq_eq_norm_sq]
  rfl

theorem disk_sq {A : Type*} [NormedAddCommGroup A] (f : ℂ → A) :
    diskNorm f ^ 2 = ∫ z, ‖f z‖^2 ∂area :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

theorem l2_int {E : Type*} [NormedAddCommGroup E] {ν : Measure ℂ} (f : Lp E 2 ν) :
    Integrable (fun x => ‖f x‖^2) ν := (memLp_two_iff_integrable_sq_norm (Lp.memLp f).1).mp (Lp.memLp f)

variable {Ω : Set ℂ} {p : ℂ} {c : Chart Ω p} {μ : ℝ} {Y Z : ℂ → Vec}

theorem Traces.mass_eq (a : Traces c μ Y Z) (hp : 0 < μ) :
    4 * diskNorm Y ^ 2 = μ * (‖a.y 0‖^2 + ‖a.y 1‖^2) := by
  let f := fun x => ‖a.y 0 x‖^2 + ‖a.y 1 x‖^2
  have h : (∫ z, ‖Y z‖^2 ∂area) = ∫ z, c.m μ z * f (c.φ z) ∂area := by
    apply integral_congr_ae
    filter_upwards [a.val 0,a.val 1] with z he ho
    rw [vecNorm,he,ho,norm_mul,norm_mul,mul_pow,mul_pow,Wave3.weight_nsq (c.m_nonneg hp z)]
    exact (mul_add _ _ _).symm
  rw [disk_sq,h,c.pull]
  unfold f
  rw [integral_add (l2_int _) (l2_int _),l2_energy,l2_energy]
  ring

theorem trace_square (a : Traces c μ Y Z) (i : Fin 2) :
    ∀ᵐ z ∂area, 4*‖Z z i‖^2 =
      ‖deriv c.φ z‖^2 * (‖a.v i (c.φ z)‖^2 + ‖a.w i (c.φ z)‖^2) := by
  filter_upwards [a.der i] with z hz
  have h := congrArg (fun b : ℂ => ‖b‖^2) hz
  simp only [norm_mul,mul_pow,Complex.norm_ofNat,Real.norm_eq_abs,sq_abs] at h
  have hp (x y : ℝ) : ‖(x:ℂ)+y*I‖^2 = ‖x‖^2 + ‖y‖^2 := by
    rw [Complex.sq_norm, normSq_apply,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
    simp
    ring
  simpa only [hp,show (2:ℝ)^2 = 4 by norm_num] using h

theorem Traces.der_eq (a : Traces c μ Y Z) :
    4 * diskNorm Z ^ 2 = (‖a.v 0‖^2+‖a.w 0‖^2)+(‖a.v 1‖^2+‖a.w 1‖^2) := by
  let f := fun i : Fin 2 => fun x => ‖a.v i x‖^2 + ‖a.w i x‖^2
  have e := change Bopen c.hol c.onto.injOn (fun x => f 0 x + f 1 x)
  rw [c.image] at e
  have hi (i : Fin 2) := (l2_int (a.v i)).add (l2_int (a.w i))
  unfold f at e
  erw [integral_add (hi 0) (hi 1),integral_add (l2_int _) (l2_int _),
    integral_add (l2_int _) (l2_int _),l2_energy,l2_energy,l2_energy,l2_energy] at e
  rw [disk_sq,← integral_const_mul,e,← area_eq]
  apply integral_congr_ae
  filter_upwards [trace_square a 0,trace_square a 1] with z h0 h1
  rw [vecNorm,mul_add,h0,h1,← mul_add]

structure Gap (Ω : Set ℂ) (μ : ℝ) where
  e : Scalar (volume.restrict Ω)
  ne : e ≠ 0
  const : (e,0) ∈ fullGraph Ω (volume.restrict Ω)
  gap : MeanZeroBound (fullGraph Ω (volume.restrict Ω)) e μ

def Potential (Ω : Set ℂ) := HasPotential (zeroGraph Ω (volume.restrict Ω))
    (fullGraph Ω (volume.restrict Ω)) (rotate (volume.restrict Ω))

def Traces.fields (a : Traces c μ Y Z) (ha : volume Ω ≠ ⊤) (hμ : 0 < μ)
    (k : Gap Ω μ) (hv : Potential Ω) :
    FieldData Ω μ (diskNorm Y) (diskNorm Z) where
  Y := a.y
  divY := a.v
  curlY := a.w
  e := k.e
  ne := k.ne
  const := k.const
  gap := k.gap
  dirichlet := dirichlet_from_gap ha k.ne k.gap
  potential := hv
  div := a.div
  curl := a.curl
  mass := a.mass_eq hμ
  deriv := a.der_eq

end
end HotSpots.Physical



namespace HotSpots.Physical
open MeasureTheory Complex Set Metric Transfer Interior Filter
open scoped Topology ComplexConjugate
noncomputable section

open Wirtinger Wave3 Derivative3
open scoped ContDiff

theorem B_zero : (0 : ℂ) ∈ B := by simp [B]

theorem of_sq {z : ℂ} (hz : normSq z < 1) : z ∈ B := by rwa [← sqB]

theorem noOrigin : ∀ᵐ z ∂area, z ≠ 0 := by
  rw [area_eq]
  apply ae_restrict_of_ae
  rw [ae_iff]
  simp

theorem quotient_bound {H : ℂ → ℂ} (hc : ContinuousOn H B) (hz : H 0 = 0)
    (hd : DifferentiableAt ℝ H 0) :
    ∃ K : ℝ, ∀ z : ℂ, normSq z ≤ 1/2 → normSq (H z / conj z) ≤ K := by
  have hk : closedBall (0:ℂ) (3/4) ⊆ B := by
    intro z h
    rw [mem_closedBall, dist_zero_right] at h
    change ‖z‖ < 1
    linarith
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:ℂ) (3/4)).exists_bound_of_continuousOn (hc.mono hk)
  obtain ⟨C,hC,hl⟩ := hd.isBigO_sub.exists_pos
  obtain ⟨r,hr,hrc⟩ := Metric.eventually_nhds_iff.mp hl.bound
  refine ⟨(max C (M/r))^2,fun z h => ?_⟩
  rw [normSq_eq_norm_sq]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [norm_div, norm_conj]
  by_cases h0 : z = 0
  · simp only [h0,norm_zero,div_zero]; exact le_max_of_le_left hC.le
  rw [div_le_iff₀ (norm_pos_iff.mpr h0)]
  by_cases hn : ‖z‖ < r
  · have he := hrc (show dist z 0 < r by rwa [dist_zero_right])
    simp only [hz, sub_zero] at he
    exact he.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · have hm := hM z (by
      rw [mem_closedBall,dist_zero_right]
      nlinarith [normSq_eq_norm_sq z, norm_nonneg z])
    have ha := (div_le_iff₀ hr).mp (le_max_right C (M/r))
    exact hm.trans (ha.trans (mul_le_mul_of_nonneg_left (le_of_not_gt hn)
      (le_max_of_le_left hC.le)))

/-- A remaining local analytic input. S is a smooth primitive with the
specified two derivatives. No L² bound or estimates are imposed on S. -/
structure Primitive {Ω : Set ℂ} {p : ℂ} {u : ℂ → ℝ} {μ : ℝ}
    (c : Chart Ω p) (a : Mode Ω u μ) (hs : μ * volume.real Ω ≤ 112/33 * Real.pi) where
  S : ℂ → ℂ
  smooth : ∀ z : ℂ, normSq z < 1 → ContDiffAt ℝ 2 S z
  zero : S 0 = 0
  first : ∀ z ∈ B, D S z = D (c.residual u μ) z
  second : Db S =ᵐ[area] solution (c.source u μ) (c.source_good a hs)

namespace Primitive
variable {Ω : Set ℂ} {p : ℂ} {u : ℂ → ℝ} {μ : ℝ}
    {c : Chart Ω p} {a : Mode Ω u μ} {hs : μ * volume.real Ω ≤ 112/33 * Real.pi}
    (r : Primitive c a hs)

def P (z : ℂ) := if z = 0 then D r.S 0 else r.S z / z
def Q (z : ℂ) := (c.residual u μ z - r.S z) / conj z

theorem PS (z : ℂ) (_ : normSq z < 1) : r.S z = z * r.P z := by
  by_cases hz : z = 0
  · simp [hz,r.zero]
  simp [P,hz,mul_div_cancel₀]

theorem P0 : r.P 0 = D r.S 0 := by simp [P]

theorem fact (z : ℂ) (hz : z ∈ B) :
    c.residual u μ z = Split.U z (r.P z) (r.Q z) := by
  unfold Split.U Q
  rw [← r.PS z (normSq_small hz)]
  by_cases h : z = 0
  · simp [h,r.zero,c.vanishes]
  rw [mul_div_cancel₀ _ (by simpa using h)]
  abel

theorem Db0 : Db r.S 0 = 0 := by
  apply representative_zero _ r.second
  have h := ((r.smooth 0 (by simp)).fderiv_right (m:=1) (by norm_num)).differentiableAt (by simp)
  unfold Db W
  exact ((differentiableAt_const _).mul ((h.clm_apply (differentiableAt_const 1)).add
    ((h.clm_apply (differentiableAt_const I)).const_mul I))).continuousAt

theorem iD : Integrable (fun z => normSq (D r.S z)) area := by
  refine (c.deriv_int a).congr ?_
  filter_upwards [memB] with z hz
  rw [r.first z hz]

theorem q_bound : ∃ K : ℝ, ∀ z : ℂ, normSq z ≤ 1/2 → normSq (r.Q z) ≤ K := by
  have hd (z : ℂ) (hz : z ∈ B) : DifferentiableAt ℝ (fun x => c.residual u μ x - r.S x) z :=
    (c.res_diff a hz).sub ((r.smooth z (normSq_small hz)).differentiableAt (by norm_num))
  exact quotient_bound (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
    (by simp [r.zero,c.vanishes]) (hd 0 B_zero)

theorem measQ : AEStronglyMeasurable r.Q area := by
  have hc : ContinuousOn (c.residual u μ) B :=
    fun z hz => (c.res_diff a hz).continuousAt.continuousWithinAt
  have hd : ContinuousOn r.S B := fun z hz =>
    (r.smooth z (normSq_small hz)).continuousAt.continuousWithinAt
  rw [area_eq]
  have hn : AEMeasurable (fun z => conj z) (volume.restrict B) := continuous_conj.measurable.aemeasurable
  have hk : AEMeasurable (fun z => c.residual u μ z - r.S z) (volume.restrict B) :=
    ((hc.sub hd).aestronglyMeasurable Bopen.measurableSet).aemeasurable
  unfold Q
  exact (hk.div hn).aestronglyMeasurable

theorem imass : Integrable (fun z => c.m μ z * normSq (Split.U z (r.P z) (r.Q z))) area := by
  apply (c.res_mass a).congr
  filter_upwards [memB] with z hz
  rw [r.fact z hz]

theorem iloc : Integrable (fun z =>
    Split.d z^2 * c.m μ z * normSq (Split.U z (r.P z) (r.Q z))) area := by
  have hc : Continuous (fun z : ℂ => Split.d z^2) :=
    (continuous_const.sub continuous_normSq).pow 2
  simp only [mul_assoc]
  apply r.imass.mono' (hc.aestronglyMeasurable.mul r.imass.1)
  filter_upwards [memB] with z hz
  have hm := c.m_nonneg a.pos z
  simp only [Pi.mul_apply]
  rw [Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (sq_nonneg _) (mul_nonneg hm (normSq_nonneg _)))]
  apply mul_le_of_le_one_left (mul_nonneg hm (normSq_nonneg _))
  unfold Split.d
  nlinarith [normSq_small hz,normSq_nonneg z]

theorem iA : Integrable (fun z => Split.d z^2 * normSq (Db r.P z)) area ∧
    (∫ z, Split.d z^2 * normSq (Db r.P z) ∂area) = correction (c.source u μ) (c.source_good a hs) :=
  correction_energy _ ((split_Db r.smooth r.PS).trans r.second)

theorem iAS : Integrable (fun z => Split.d z^2 * normSq (Db r.S z)) area := by
  refine r.iA.1.mono' ?_ ?_
  · have hc : ContinuousOn (Db r.S) B := by
      intro z hz
      have h := ((r.smooth z (normSq_small hz)).fderiv_right (m:=1)
        (by norm_num)).differentiableAt (by simp)
      exact ((differentiableAt_const _).mul ((h.clm_apply (differentiableAt_const _)).add
        ((h.clm_apply (differentiableAt_const _)).const_mul I))).continuousAt.continuousWithinAt
    rw [area_eq]
    exact (((continuous_const.sub continuous_normSq).pow 2).continuousOn.mul
      (continuous_normSq.comp_continuousOn hc)).aestronglyMeasurable Bopen.measurableSet
  filter_upwards [memB, split_Db r.smooth r.PS] with z hz hb
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (normSq_nonneg _)),← hb,normSq_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (normSq_nonneg _) (normSq_small hz).le)
    (sq_nonneg _)

end Primitive
end
end HotSpots.Physical



namespace HotSpots.Physical
open MeasureTheory Complex Set Metric Transfer Interior Filter
open scoped Topology ComplexConjugate
noncomputable section

open Wirtinger Wave3 Derivative3
open scoped ContDiff
namespace Primitive
variable {Ω : Set ℂ} {p : ℂ} {u : ℂ → ℝ} {μ : ℝ}
    {c : Chart Ω p} {a : Mode Ω u μ} {hs : μ * volume.real Ω ≤ 112/33 * Real.pi}
    (r : Primitive c a hs)


theorem ip : Integrable (fun z => normSq (r.P z)) area :=
  iP r.smooth r.PS r.Db0 r.P0 (Hardy3.hardy r.smooth r.iD r.iAS)

theorem igain : Integrable (fun z => Split.gain z (r.P z) (r.Q z) (c.m μ z)) area :=
  Gain3.igain (c.int_m a) (split_meas (split_smooth r.smooth r.PS)).1 r.measQ
    r.ip r.imass (memB.mono fun _ hz => c.cap a.fin a.pos hs hz)
    (c.ae_nn a.pos) r.q_bound

def T := Real.sqrt (∫ z, normSq (D r.S z) ∂area)
def Tx := Real.sqrt ((∫ z, normSq (2*z*r.P z+z^2*D r.P z)+normSq (D r.P z) ∂area)/2)
def M := Real.sqrt (mass (c.m μ) r.P r.Q)
def Mx := Real.sqrt (pairMass (c.m μ) r.P r.Q)

theorem M_sq : r.M^2 = mass (c.m μ) r.P r.Q :=
  Real.sq_sqrt (integral_nonneg (fun z => mul_nonneg (c.m_nonneg a.pos z) (normSq_nonneg _)))

theorem Mx_sq : r.Mx^2 = pairMass (c.m μ) r.P r.Q :=
  Real.sq_sqrt (integral_nonneg (fun z => mul_nonneg (c.m_nonneg a.pos z)
    (add_nonneg (normSq_nonneg _) (normSq_nonneg _))))

def deriv_data : SplitData r.P r.T r.Tx (correction (c.source u μ) (c.source_good a hs)) where
  smooth := split_smooth r.smooth r.PS
  center := split_center r.smooth r.PS r.Db0 r.P0
  iP := r.ip
  iX := iX r.smooth r.PS r.Db0 r.P0 r.ip r.iD
  iU := r.iD.congr (by
    filter_upwards [split_D r.smooth r.PS] with z hz
    rw [← hz])
  iA := r.iA.1
  eX := by
    unfold Tx
    rw [Real.sq_sqrt (div_nonneg (integral_nonneg fun _ =>
      add_nonneg (normSq_nonneg _) (normSq_nonneg _)) (by norm_num))]
    ring
  eU := by
    rw [T,Real.sq_sqrt (integral_nonneg fun _ => normSq_nonneg _)]
    apply integral_congr_ae
    filter_upwards [split_D r.smooth r.PS] with z hz
    rw [← hz]
  eA := r.iA.2

def Y := yMass μ c.φ p (c.m μ) r.P r.Q (turn u p)
def Z := yD μ c.φ p r.P (D r.P) (turn u p)
end Primitive
end
end HotSpots.Physical



namespace HotSpots.Physical
open MeasureTheory Complex Set Metric Transfer Interior Filter
open scoped Topology ComplexConjugate
noncomputable section

open Wirtinger Wave3 Derivative3
open scoped ContDiff
namespace Primitive
variable {Ω : Set ℂ} {p : ℂ} {u : ℂ → ℝ} {μ : ℝ}
    {c : Chart Ω p} {a : Mode Ω u μ} {hs : μ * volume.real Ω ≤ 112/33 * Real.pi}
    (r : Primitive c a hs)

theorem fMass_sq {z : ℂ} (hz : z ∈ B) :
    ‖fMass μ c.φ p (c.m μ) r.P r.Q (turn u p) z‖^2 = c.m μ z * density u (c.φ z) := by
  unfold fMass uMass vMass
  rw [← r.fact z hz,Chart.residual]
  have h (x y z b : ℂ) : b * (x - y*z) + y * (b*z) = b*x := by ring
  rw [h, norm_mul,mul_pow,weight_nsq (c.m_nonneg a.pos z),Chart.F,
    Function.comp_apply,turn_norm,density]

theorem fD_ae :
    fD μ c.φ p r.P (D r.P) (turn u p) =ᵐ[area] D (c.F u) := by
  filter_upwards [memB,split_D r.smooth r.PS] with z hz he
  unfold fD uD
  rw [he, r.first z hz, c.res_D a hz, sub_add_cancel]

theorem norm_formula (ha : 0 < μ) (u : ℂ → ℝ) {f : ℂ → ℂ}
    (h : (∫ z, ‖f z‖^2 ∂area) = μ / 4 * (μ * ∫ x in Ω, (u x)^2)) :
    μ * Real.sqrt (∫ x in Ω, (u x)^2) / 2 = diskNorm f := by
  unfold diskNorm
  have hp : 0 ≤ ∫ x in Ω, (u x)^2 := integral_nonneg fun _ => sq_nonneg _
  rw [h, show μ/4 * (μ * ∫ x in Ω, (u x)^2) =
    (μ * Real.sqrt (∫ x in Ω, (u x)^2) / 2)^2 by
      rw [div_pow,mul_pow,Real.sq_sqrt hp];ring, Real.sqrt_sq (by positivity)]

def wave_input : Wave3.Input μ c.φ p (c.m μ) r.P r.Q (D r.P)
    (μ * Real.sqrt (∫ x in Ω, (u x)^2) / 2) (diskNorm r.Y) (diskNorm r.Z)
    (μ * (∫ x in Ω, weighted u c.h x) / 4) (5/3 * ‖fderiv ℝ u p‖) where
  c := turn u p
  measurableP := (split_meas r.deriv_data.smooth).1
  measurableQ := r.measQ
  measurableT := (split_meas r.deriv_data.smooth).2
  integrableM := c.int_m a
  area_cap := by rw [c.total]; linarith only [hs]
  base_mass := by
    apply norm_formula a.pos
    rw [← a.en, ← c.pull]
    exact integral_congr_ae (memB.mono fun _ hz => r.fMass_sq hz)
  base_deriv := by
    apply norm_formula a.pos
    rw [← integral_const_mul, ← c.pull]
    apply integral_congr_ae
    filter_upwards [memB,r.fD_ae] with z hz he
    rw [he,Complex.sq_norm,c.F_norm a hz]
  restored_mass := rfl
  restored_deriv := rfl
  weighted := by
    rw [← c.pull_weighted]
    apply integral_congr_ae
    filter_upwards [memB] with z hz
    rw [r.fMass_sq hz,mul_assoc]
  scale := by rw [turn_norm]

/-- Assembly with no integral identities, positivity bounds, cutoff sequences,
wave operators, or scalar comparison estimates supplied by the caller.
The unresolved inputs are listed explicitly in the type and in Primitive. -/
def comparisonData (k : Gap Ω μ) (hpot : Potential Ω) (w : Traces c μ r.Y r.Z) :
    ComparisonData Ω u μ p where
  h := c.h
  cont := c.holo.continuousOn
  maps := fun _ hz => c.inverse.1.mapsTo c.onto.surjOn hz
  centre := c.h_zero
  onto := c.inverse.symm.bijOn (c.inverse.1.mapsTo c.onto.surjOn) c.onto.mapsTo
  holomorphic := c.holo
  inverse := c.φ
  inv_left := c.inverse.2
  inv_right := c.inverse.1
  inv_holo := c.hol
  m := c.m μ
  conformal_mass := fun _ _ => rfl
  g := c.source u μ
  good := c.source_good a hs
  P := r.P
  Q := r.Q
  nonneg := c.ae_nn a.pos
  cap := memB.mono (fun _ hz => c.cap a.fin a.pos hs hz)
  imass := r.imass
  igain := r.igain
  iloc := r.iloc
  irhs := rhs_integrable r.fact (c.load_int a hs)
  N := μ * Real.sqrt (∫ x in Ω, (u x)^2) / 2
  M := r.M
  T := r.T
  Mx := r.Mx
  Tx := r.Tx
  My := diskNorm r.Y
  Ty := diskNorm r.Z
  D := μ * (∫ x in Ω, weighted u c.h x) / 4
  s := 5/3 * ‖fderiv ℝ u p‖
  hm := Real.sqrt_nonneg _
  ht := Real.sqrt_nonneg _
  hmx := Real.sqrt_nonneg _
  htx := Real.sqrt_nonneg _
  hty := Real.sqrt_nonneg _
  base := rfl
  changeVar := rfl
  scale := rfl
  Mdef := r.M_sq
  MXdef := r.Mx_sq
  forcing := fun z hz => by unfold Chart.source force; rw [r.fact z (of_sq hz)]
  cutoffs := Derivative3.build r.deriv_data
  fields := w.fields a.fin a.pos k hpot
  wave := r.wave_input.toWave a.pos c.hol (fun _ _ => rfl)
    (Derivative3.build r.deriv_data) (c.ae_nn a.pos) r.imass r.igain r.M_sq r.Mx_sq
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

end Primitive
end
end HotSpots.Physical




/-!
## From the weak Neumann graph to the pointwise interior equation

We test both weak identities with the same compact gradient, transpose
both derivatives onto the C² representative, and separate continuous
residuals with an explicit smooth bump. No boundary trace is involved.
-/

namespace HotSpots.Physical
open MeasureTheory Complex Filter HotSpots.Flux HotSpots.Flux.Plane
open scoped InnerProductSpace ContDiff Topology
noncomputable section

variable {Ω : Set ℂ}

def secondDir (v : ℂ → ℝ) (a : ℂ) := dir (dir v a) a
def testTrace (v : ℂ → ℝ) (z : ℂ) := secondDir v 1 z + secondDir v I z

/-- The same compact gradient can serve in the Neumann equation and
as the vector test in the definition of the full weak gradient graph. -/
theorem pair_of_test {v : ℂ → ℝ} (hv : Test Ω 2 v) :
    ∃ (s t : Scalar (volume.restrict Ω)) (w : Field (volume.restrict Ω)),
      (s,w) ∈ fullGraph Ω (volume.restrict Ω) ∧
      (t,w) ∈ vectorTests Ω (volume.restrict Ω) ∧
      (∀ᵐ z ∂volume.restrict Ω, s z = v z) ∧
      (∀ᵐ z ∂volume.restrict Ω, t z = testTrace v z) := by
  let ν := volume.restrict Ω
  let V := fun z => (dir v 1 z : ℂ) + I * (dir v I z : ℂ)
  have hx := test_dir Ω hv 1
  have hy := test_dir Ω hv I
  have h1 : MemLp v 2 ν := hv.1.continuous.memLp_of_hasCompactSupport hv.2.1
  have h2 : MemLp V 2 ν := by
    have hc : Continuous V := (continuous_ofReal.comp hx.1.continuous).add
      (continuous_const.mul (continuous_ofReal.comp hy.1.continuous))
    have hcx : HasCompactSupport (fun z => (dir v 1 z : ℂ)) :=
      hx.2.1.comp_left (g := Complex.ofReal) ofReal_zero
    have hcy : HasCompactSupport (fun z => (dir v I z : ℂ)) :=
      hy.2.1.comp_left (g := Complex.ofReal) ofReal_zero
    exact hc.memLp_of_hasCompactSupport (hcx.add (hcy.mul_left (f := fun _ => I)))
  have h3 : MemLp (testTrace v) 2 ν := by
    have hc : Continuous (testTrace v) :=
      ((hx.1.continuous_fderiv le_rfl).clm_apply continuous_const).add
        ((hy.1.continuous_fderiv le_rfl).clm_apply continuous_const)
    exact hc.memLp_of_hasCompactSupport
      ((hx.2.1.fderiv_apply ℝ 1).add (hy.2.1.fderiv_apply ℝ I))
  refine ⟨h1.toLp v, h3.toLp _, h2.toLp _, ?_, ?_, h1.coeFn_toLp, h3.coeFn_toLp⟩
  · exact smooth_full_graph (hv.1.of_le (by norm_num)) h1.coeFn_toLp h2.coeFn_toLp
  · exact ⟨dir v 1,dir v I,hx,hy,h3.coeFn_toLp,h2.coeFn_toLp⟩

/-- Distributional scalar Helmholtz equation. Only the scalar
representative is needed, since the two gradient pairings cancel. -/
theorem weak_helmholtz {u v : ℂ → ℝ} {μ : ℝ}
    {f : Scalar (volume.restrict Ω)} {G : Field (volume.restrict Ω)}
    (hn : Neumann (fullGraph Ω (volume.restrict Ω)) μ f G)
    (he : ∀ᵐ z ∂volume.restrict Ω, f z = u z)
    (hv : Test Ω 2 v) :
    (∫ z in Ω, testTrace v z * u z) + μ * (∫ z in Ω, v z * u z) = 0 := by
  obtain ⟨s,t,w,hs,ht,he1,he2⟩ := pair_of_test hv
  have h1 : ⟪s,f⟫_ℝ = ∫ z in Ω, v z * u z := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [he,he1] with z hu hz
    rw [real_scalar_inner,hz,hu]
  have h2 : ⟪t,f⟫_ℝ = ∫ z in Ω, testTrace v z * u z := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [he,he2] with z hu hz
    rw [real_scalar_inner,hz,hu]
  have h3 : ⟪t,f⟫_ℝ + ⟪w,G⟫_ℝ = 0 := hn.1 _ ht
  have h4 : ⟪G,w⟫_ℝ = μ * ⟪f,s⟫_ℝ := hn.2 _ hs
  rw [real_inner_comm G w,h4,real_inner_comm s f,h1,h2] at h3
  exact h3

end
end HotSpots.Physical

namespace HotSpots.Physical
open MeasureTheory Complex Filter HotSpots.Flux HotSpots.Flux.Plane
open scoped InnerProductSpace ContDiff Topology
noncomputable section

variable {Ω : Set ℂ}

theorem compact_product {f g : ℂ → ℝ} (hf : Continuous f) (hs : tsupport f ⊆ Ω)
    (hg : ∀ x ∈ Ω, ContinuousAt g x) : Continuous (fun z => f z * g z) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ Ω
  · exact hf.continuousAt.mul (hg x hx)
  · apply (continuousAt_const (y := (0 : ℝ))).congr
    have he := not_mem_tsupport_iff_eventuallyEq.mp (fun h => hx (hs h))
    filter_upwards [he] with z hz
    simp [hz]

theorem compact_product_int {f g : ℂ → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ Ω) (hg : ∀ x ∈ Ω, ContinuousAt g x) :
    Integrable (fun z => f z * g z) (volume.restrict Ω) :=
  ((compact_product hf hs hg).integrable_of_hasCompactSupport hc.mul_right).restrict

theorem dir_support (f : ℂ → ℝ) (v : ℂ) : tsupport (dir f v) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro z hz
  by_contra h
  apply hz
  rw [dir,(not_mem_tsupport_iff_eventuallyEq.mp h).fderiv_eq]
  simp

theorem dir_int {f g : ℂ → ℝ} (hf : Test Ω 1 f)
    (hg : ∀ x ∈ Ω, ContinuousAt g x) (a : ℂ) :
    Integrable (fun z => dir f a z * g z) (volume.restrict Ω) :=
  compact_product_int ((hf.1.continuous_fderiv le_rfl).clm_apply continuous_const)
    (hf.2.1.fderiv_apply ℝ a) ((dir_support _ _).trans hf.2.2) hg

theorem dir_cont {f : ℂ → ℝ} {x : ℂ} (h : ContDiffAt ℝ 1 f x) (a : ℂ) :
    ContinuousAt (dir f a) x :=
  ((h.fderiv_right (m := 0) (by simp)).clm_apply contDiffAt_const).continuousAt

/-- Integration by parts with a coefficient that is C¹ only on the
interior. The product is globally C¹ by the support condition. -/
theorem interior_ibp {f g : ℂ → ℝ} (hf : Test Ω 1 f)
    (hg : ∀ x ∈ Ω, ContDiffAt ℝ 1 g x) (a : ℂ) :
    (∫ z in Ω, dir f a z * g z) = -∫ z in Ω, f z * dir g a z := by
  let w := fun z => f z * g z
  have hw : Test Ω 1 w := by
    refine ⟨?_,hf.2.1.mul_right,tsupport_mul_subset_left.trans hf.2.2⟩
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ Ω
    · exact hf.1.contDiffAt.mul (hg x hx)
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      have he := not_mem_tsupport_iff_eventuallyEq.mp (fun h => hx (hf.2.2 h))
      filter_upwards [he] with z hz
      simp [w,hz]
  have h0 : (∫ z in Ω, dir w a z) = 0 := by
    have h := boundary_free_ibp hw (contDiff_const (c := (1 : ℝ))) a
    simpa [dir] using h
  have hder : dir w a = fun z => dir f a z * g z + f z * dir g a z := by
    funext z
    by_cases hz : z ∈ Ω
    · unfold w dir
      rw [fderiv_mul (hf.1.differentiable le_rfl z) ((hg z hz).differentiableAt le_rfl)]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
      ring
    · rw [(test_support_zero hw hz).2,(test_support_zero hf hz).1,(test_support_zero hf hz).2]
      ring
  rw [hder, integral_add (dir_int hf (fun x hx => (hg x hx).continuousAt) a)
      (compact_product_int hf.1.continuous hf.2.1 hf.2.2
        (fun x hx => dir_cont (hg x hx) a))] at h0
  exact eq_neg_of_add_eq_zero_left h0

theorem dir_one {u : ℂ → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) (a : ℂ) :
    ContDiffAt ℝ 1 (dir u a) z :=
  (hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const

theorem trace_eq_lap {u : ℂ → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) :
    testTrace u z = lap u z := by
  have hd : DifferentiableAt ℝ (fderiv ℝ u) z :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  unfold testTrace secondDir dir lap
  rw [fderiv_clm_apply hd (differentiableAt_const 1),
    fderiv_clm_apply hd (differentiableAt_const I)]
  simp

theorem twice_ibp {v u : ℂ → ℝ} (hv : Test Ω 2 v)
    (hu : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x) (a : ℂ) :
    (∫ z in Ω, secondDir v a z * u z) = ∫ z in Ω, v z * secondDir u a z := by
  have hv' : Test Ω 1 v := ⟨hv.1.of_le (by norm_num), hv.2⟩
  unfold secondDir
  rw [interior_ibp (test_dir Ω hv a) (fun x hx => (hu x hx).of_le (by norm_num)),
    interior_ibp hv' (fun x hx => dir_one (hu x hx) a), neg_neg]

theorem trace_ibp {v u : ℂ → ℝ} (hv : Test Ω 2 v)
    (hu : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x) :
    (∫ z in Ω, testTrace v z * u z) = ∫ z in Ω, v z * testTrace u z := by
  have h1 (a : ℂ) : Integrable (fun z => secondDir v a z * u z) (volume.restrict Ω) :=
    dir_int (test_dir Ω hv a) (fun x hx => (hu x hx).continuousAt) a
  have h2 (a : ℂ) : Integrable (fun z => v z * secondDir u a z) (volume.restrict Ω) :=
    compact_product_int hv.1.continuous hv.2.1 hv.2.2
      (fun x hx => dir_cont (dir_one (hu x hx) a) a)
  simp only [testTrace,add_mul,mul_add]
  rw [integral_add (h1 1) (h1 I),integral_add (h2 1) (h2 I),twice_ibp hv hu,twice_ibp hv hu]

end
end HotSpots.Physical

namespace HotSpots.Physical
open MeasureTheory Complex Filter Metric HotSpots.Flux HotSpots.Flux.Plane
open scoped InnerProductSpace ContDiff Topology
noncomputable section

variable {Ω : Set ℂ}

/-- A continuous scalar field annihilating all compact C² tests vanishes
pointwise. The witness test is a bump times the field value at the center. -/
theorem test_separation (ho : IsOpen Ω) {F : ℂ → ℝ}
    (hc : ∀ z ∈ Ω, ContinuousAt F z)
    (h : ∀ v, Test Ω 2 v → (∫ z in Ω, v z * F z) = 0) : ∀ x ∈ Ω, F x = 0 := by
  intro x hx
  by_contra hn
  have he : ∀ᶠ z in 𝓝 x, z ∈ Ω ∧ 0 < F x * F z :=
    (ho.eventually_mem hx).and
      ((continuousAt_const.mul (hc x hx)).tendsto.eventually
        (lt_mem_nhds (mul_self_pos.mpr hn)))
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp he
  let b : ContDiffBump x := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let v := fun z => b z * F x
  have hb : tsupport (fun z => b z) ⊆ Ω := by
    rw [b.tsupport_eq]
    exact fun _ hz => (hs hz).1
  have hv : Test Ω 2 v := ⟨b.contDiff.mul contDiff_const,b.hasCompactSupport.mul_right,
    tsupport_mul_subset_left.trans hb⟩
  have hp : 0 ≤ (fun z => v z * F z) := by
    intro z
    change 0 ≤ b z * F x * F z
    by_cases hz : z ∈ closedBall x r
    · rw [mul_assoc]
      exact mul_nonneg b.nonneg (hs hz).2.le
    · have hz' : b.rOut ≤ dist z x := (not_le.mp (mt mem_closedBall.mpr hz)).le
      simp [b.zero_of_le_dist hz']
  have hp0 : v x * F x ≠ 0 := by
    have hh := b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le)
    simpa [v,hh] using (mul_ne_zero hn hn)
  have hpos : 0 < ∫ z, v z * F z :=
    (compact_product hv.1.continuous hv.2.2 hc).integral_pos_of_hasCompactSupport_nonneg_nonzero
      hv.2.1.mul_right hp hp0
  have hz := h v hv
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero] at hz
  · exact hpos.ne' hz
  · intro z hz
    have h0 : v z = 0 :=
      (not_mem_tsupport_iff_eventuallyEq.mp (fun h => hz (hv.2.2 h))).eq_of_nhds
    rw [h0,zero_mul]

/-- The actual weak Neumann equation implies the classical scalar
Helmholtz equation for any C² interior representative. The weak gradient
does not require a separate identification with a classical gradient. -/
theorem helmholtz_from_neumann {u : ℂ → ℝ} {μ : ℝ}
    {f : Scalar (volume.restrict Ω)} {G : Field (volume.restrict Ω)}
    (ho : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω)
    (he : ∀ᵐ z ∂volume.restrict Ω, f z = u z)
    (hn : Neumann (fullGraph Ω (volume.restrict Ω)) μ f G) :
    ∀ x ∈ Ω, lap u x = -μ * u x := by
  have h : ∀ z ∈ Ω, ContDiffAt ℝ 2 u z := fun _ hz => hu.contDiffAt (ho.mem_nhds hz)
  have htr : ∀ z ∈ Ω, ContinuousAt (testTrace u) z := fun z hz =>
    (dir_cont (dir_one (h z hz) 1) 1).add (dir_cont (dir_one (h z hz) I) I)
  let R := fun z => testTrace u z + μ * u z
  have hc : ∀ z ∈ Ω, ContinuousAt R z := fun z hz =>
    (htr z hz).add (continuousAt_const.mul (h z hz).continuousAt)
  have hz : ∀ x ∈ Ω, R x = 0 := by
    apply test_separation ho hc
    intro v hv
    have h1 := weak_helmholtz hn he hv
    rw [trace_ibp hv h] at h1
    have hi := compact_product_int hv.1.continuous hv.2.1 hv.2.2 htr
    have hj := compact_product_int hv.1.continuous hv.2.1 hv.2.2
      (fun z hz => (h z hz).continuousAt)
    rw [← integral_const_mul, ← integral_add hi (hj.const_mul μ)] at h1
    refine Eq.trans ?_ h1
    apply integral_congr_ae
    refine Eventually.of_forall fun z => ?_
    dsimp only [R]
    ring
  intro x hx
  have hh := hz x hx
  rw [neg_mul,← trace_eq_lap (h x hx)]
  exact eq_neg_of_add_eq_zero_left hh

end
end HotSpots.Physical

namespace HotSpots.Physical
open MeasureTheory Complex HotSpots.Flux HotSpots.Flux.Plane
open scoped InnerProductSpace ContDiff
noncomputable section

/-- Direct version for an attained mean-zero Rayleigh bound. -/
theorem helmholtz_from_attainment {Ω : Set ℂ} {u : ℂ → ℝ} {μ : ℝ}
    {f e : Scalar (volume.restrict Ω)} {G : Field (volume.restrict Ω)}
    (ho : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω)
    (hu' : ∀ᵐ z ∂volume.restrict Ω, f z = u z)
    (he : e ≠ 0) (hconst : (e,0) ∈ fullGraph Ω (volume.restrict Ω))
    (hgap : MeanZeroBound (fullGraph Ω (volume.restrict Ω)) e μ)
    (hf : (f,G) ∈ fullGraph Ω (volume.restrict Ω))
    (hmean : ⟪f,e⟫_ℝ = 0) (heq : μ * ‖f‖^2 = ‖G‖^2) :
    ∀ x ∈ Ω, lap u x = -μ * u x :=
  helmholtz_from_neumann ho hu hu' (variational he hconst hgap hf hmean heq)

end
end HotSpots.Physical



/-!
## Pointwise identification of the weighted first-order solution

A C¹ interior representative and a continuous datum suffice for the
pointwise equation. The proof uses a bilinear complex test pairing.
-/

namespace HotSpots.Transfer
open MeasureTheory Complex Metric Filter HotSpots.Wirtinger
open scoped InnerProductSpace ContDiff Topology ComplexConjugate
noncomputable section

theorem D_continuousAt {A : ℂ → ℂ} {z : ℂ} (h : ContDiffAt ℝ 1 A z) :
    ContinuousAt (D A) z := by
  have hd : ContDiffAt ℝ 0 (fderiv ℝ A) z := h.fderiv_right (by simp)
  exact continuousAt_const.mul (((hd.clm_apply contDiffAt_const).continuousAt).add
    (continuousAt_const.mul (hd.clm_apply contDiffAt_const).continuousAt))

theorem D_support (v : ℂ → ℂ) : tsupport (D v) ⊆ tsupport v := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro z hz
  by_contra h
  apply hz
  unfold D W
  rw [(not_mem_tsupport_iff_eventuallyEq.mp h).fderiv_eq]
  simp

theorem complex_product_cont {Ω : Set ℂ} {v A : ℂ → ℂ}
    (hv : Continuous v) (hs : tsupport v ⊆ Ω)
    (hA : ∀ x ∈ Ω, ContinuousAt A x) : Continuous (fun z => v z * A z) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ Ω
  · exact hv.continuousAt.mul (hA x hx)
  · apply (continuousAt_const (y := (0 : ℂ))).congr
    have he := not_mem_tsupport_iff_eventuallyEq.mp (fun h => hx (hs h))
    filter_upwards [he] with z hz
    simp [hz]

theorem complex_product_int {Ω : Set ℂ} {v A : ℂ → ℂ}
    (hv : Continuous v) (hc : HasCompactSupport v) (hs : tsupport v ⊆ Ω)
    (hA : ∀ x ∈ Ω, ContinuousAt A x) : Integrable (fun z => v z * A z) volume :=
  (complex_product_cont hv hs hA).integrable_of_hasCompactSupport hc.mul_right

theorem integral_D_zero {p : ℂ → ℂ} (h : ContDiff ℝ 1 p) (hc : HasCompactSupport p) :
    (∫ z, D p z) = 0 := by
  have he := DiskWeak.integral_Db_zero (p := fun z => conj (p z))
    (conjCLE.contDiff.comp h) (hc.comp_left (g := starRingEnd ℂ) (map_zero _))
  have hdb (z : ℂ) : Db (fun z => conj (p z)) z = conj (D p z) :=
    DiskWeak.Db_conj_fun (h.differentiable le_rfl z)
  simp only [hdb,integral_conj,map_eq_zero] at he
  exact he

/-- Transposing the Wirtinger derivative onto a representative only
requires C¹ on a neighborhood of the test support. -/
theorem D_ibp {Ω : Set ℂ} {A v : ℂ → ℂ} (hA : ∀ x ∈ Ω, ContDiffAt ℝ 1 A x)
    (hv : ContDiff ℝ 1 v) (hc : HasCompactSupport v) (hs : tsupport v ⊆ Ω) :
    (∫ z, D v z * A z) = -(∫ z, v z * D A z) := by
  let w := fun z => v z * A z
  have hw : ContDiff ℝ 1 w := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ Ω
    · exact hv.contDiffAt.mul (hA z hz)
    · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      have he := not_mem_tsupport_iff_eventuallyEq.mp (fun h => hz (hs h))
      filter_upwards [he] with y hy
      simp [w,hy]
  have h0 := integral_D_zero hw (show HasCompactSupport w from hc.mul_right)
  have hprod : D w = fun z => D v z * A z + v z * D A z := by
    funext z
    by_cases hz : z ∈ Ω
    · exact w_mul (-I) (hv.differentiable le_rfl z) ((hA z hz).differentiableAt le_rfl)
    · have hsub : tsupport w ⊆ tsupport v := tsupport_mul_subset_left
      rw [Removal.zero_off ((D_support w).trans (hsub.trans hs)) hz,
          Removal.zero_off ((D_support v).trans hs) hz,Removal.zero_off hs hz]
      ring
  have hd : Continuous (D v) :=
    continuous_iff_continuousAt.mpr fun _ => D_continuousAt hv.contDiffAt
  have hd' : HasCompactSupport (D v) :=
    hc.of_isClosed_subset (isClosed_tsupport _) (D_support v)
  rw [hprod, integral_add
    (complex_product_int hd hd' ((D_support v).trans hs) (fun z hz => (hA z hz).continuousAt))
    (complex_product_int hv.continuous hc hs (fun z hz => D_continuousAt (hA z hz)))] at h0
  exact eq_neg_of_add_eq_zero_left h0

end
end HotSpots.Transfer

namespace HotSpots.Transfer
open MeasureTheory Complex Metric Filter HotSpots.Wirtinger
open scoped InnerProductSpace ContDiff Topology ComplexConjugate
noncomputable section

/-- A smooth bump times the conjugate of the center value separates
a continuous nonzero complex field from zero in the bilinear pairing. -/
theorem complex_test_separation {Ω : Set ℂ} (ho : IsOpen Ω) {F : ℂ → ℂ}
    (hF : ∀ z ∈ Ω, ContinuousAt F z)
    (h : ∀ v : ℂ → ℂ, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ Ω →
      (∫ z, v z * F z) = 0) : ∀ x ∈ Ω, F x = 0 := by
  intro x hx
  by_contra hn
  let a : ℂ := conj (F x)
  have ha : 0 < (a * F x).re := by
    unfold a
    rw [mul_comm, mul_conj, ofReal_re]
    exact normSq_pos.mpr hn
  have hca : ContinuousAt (fun z => (a * F z).re) x :=
    continuous_re.continuousAt.comp (continuousAt_const.mul (hF x hx))
  have he : ∀ᶠ z in 𝓝 x, z ∈ Ω ∧ 0 < (a * F z).re :=
    (ho.eventually_mem hx).and
      (hca.tendsto.eventually (lt_mem_nhds ha))
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp he
  let b : ContDiffBump x := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let v := fun z => (b z : ℂ) * a
  have hv : ContDiff ℝ ∞ v := (ofRealCLM.contDiff.comp b.contDiff).mul contDiff_const
  have hb : HasCompactSupport (fun z => (b z : ℂ)) :=
    b.hasCompactSupport.comp_left (g := Complex.ofReal) ofReal_zero
  have hc : HasCompactSupport v := hb.mul_right
  have hs' : tsupport v ⊆ Ω := by
    have hsub : closedBall x r ⊆ Ω := fun _ hz => (hs hz).1
    apply Set.Subset.trans _ hsub
    apply closure_minimal _ isClosed_closedBall
    intro z hz
    apply Classical.byContradiction
    intro hnot
    have hfar : b.rOut ≤ dist z x := (not_le.mp (mt mem_closedBall.mpr hnot)).le
    apply hz
    simp [v,b.zero_of_le_dist hfar]
  have hh (z : ℂ) : (v z * F z).re = b z * (a * F z).re := by
    unfold v
    rw [mul_assoc, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  have hp : 0 ≤ (fun z => (v z * F z).re) := by
    intro z
    change 0 ≤ (v z * F z).re
    rw [hh]
    by_cases hz : z ∈ closedBall x r
    · exact mul_nonneg b.nonneg (hs hz).2.le
    · have hz' : b.rOut ≤ dist z x := (not_le.mp (mt mem_closedBall.mpr hz)).le
      rw [b.zero_of_le_dist hz',zero_mul]
  have hp0 : (v x * F x).re ≠ 0 := by
    rw [hh,b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le),one_mul]
    exact ha.ne'
  have hcont := complex_product_cont hv.continuous hs' hF
  have hcomp : HasCompactSupport (fun z => v z * F z) := hc.mul_right
  have hpos : 0 < ∫ z, (v z * F z).re :=
    (continuous_re.comp hcont).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (hcomp.comp_left (g := Complex.re) Complex.zero_re) hp hp0
  have hi := complex_product_int hv.continuous hc hs' hF
  have hi' : (∫ z, (v z * F z).re) = (∫ z, v z * F z).re := integral_re hi
  rw [hi', h v hv hc hs', zero_re] at hpos
  exact lt_irrefl _ hpos

/-- A C¹ representative of the weighted solution satisfies the first
order equation pointwise on the entire open unit disk. -/
theorem representative_strong {g A : ℂ → ℂ} (hg : Good g)
    (he : A =ᵐ[area] solution g hg)
    (hA : ContDiffOn ℝ 1 A {z | normSq z < 1})
    (hc : ContinuousOn g {z | normSq z < 1}) :
    ∀ z ∈ {z | normSq z < 1}, D A z = g z := by
  let Ω := {z : ℂ | normSq z < 1}
  have ho : IsOpen Ω := isOpen_lt continuous_normSq continuous_const
  have ha : ∀ z ∈ Ω, ContDiffAt ℝ 1 A z := fun _ hz => hA.contDiffAt (ho.mem_nhds hz)
  have hg' : ∀ z ∈ Ω, ContinuousAt g z := fun _ hz => hc.continuousAt (ho.mem_nhds hz)
  have hd : ∀ z ∈ Ω, ContinuousAt (D A) z :=
    fun z hz => D_continuousAt (ha z hz)
  have hr : ∀ z ∈ Ω, D A z - g z = 0 := by
    apply complex_test_separation (F := fun z => D A z - g z) ho
      (fun z hz => (hd z hz).sub (hg' z hz))
    intro v hv hv' hs
    have hv1 : ContDiff ℝ 1 v := hv.of_le (by simp)
    have hw := representative_weak hg he hv hv' hs
    rw [D_ibp ha hv1 hv' hs, neg_inj] at hw
    simp only [mul_sub]
    rw [integral_sub (complex_product_int hv.continuous hv' hs hd)
      (complex_product_int hv.continuous hv' hs hg'),hw,sub_self]
  exact fun z hz => sub_eq_zero.mp (hr z hz)

theorem representative_strong_B {g A : ℂ → ℂ} (hg : Good g)
    (he : A =ᵐ[area] solution g hg)
    (hA : ContDiffOn ℝ 1 A Physical.B) (hc : ContinuousOn g Physical.B) :
    ∀ z ∈ Physical.B, D A z = g z := by
  rw [← Physical.sqB] at hA hc ⊢
  exact representative_strong hg he hA hc

end
end HotSpots.Transfer



namespace HotSpots.Physical
open MeasureTheory Complex Set Metric Transfer Interior Filter
open scoped Topology ComplexConjugate ContDiff
open Wave3 Wirtinger
noncomputable section

theorem Db_comp {W φ : ℂ → ℂ} {z : ℂ} (hw : DifferentiableAt ℝ W (φ z))
    (hp : DifferentiableAt ℂ φ z) :
    Db (W ∘ φ) z = Db W (φ z) * conj (deriv φ z) := by
  have h := hw.hasFDerivAt.comp z (hp.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  have h1 (x : ℂ) : fderiv ℝ W (φ z) x = (x.re : ℂ)*fderiv ℝ W (φ z) 1 +
      (x.im : ℂ)*fderiv ℝ W (φ z) I := by
    have e : x = x.re • (1:ℂ) + x.im • I := by simp [Complex.real_smul]
    conv => lhs; rw [e,map_add,map_smul,map_smul]
    simp only [Complex.real_smul]
  unfold Wirtinger.Db Wirtinger.W
  rw [h.fderiv]
  change (2:ℂ)⁻¹ * (fderiv ℝ W (φ z) (1*deriv φ z) +
    I * fderiv ℝ W (φ z) (I*deriv φ z)) = _
  rw [one_mul, h1 (deriv φ z), h1 (I*deriv φ z), I_mul_re, I_mul_im, ofReal_neg]
  conv => rhs; rhs; rw [← Complex.re_add_im (conj (deriv φ z)), conj_re, conj_im, ofReal_neg]
  ring_nf
  rw [I_sq]
  ring

theorem Db_real_turn {u : ℂ → ℝ} {x : ℂ} (hu : DifferentiableAt ℝ u x) :
    I * Db (fun y => (u y : ℂ)) x = turn u x / 2 := by
  have h := ofRealCLM.hasFDerivAt.comp x hu.hasFDerivAt
  simp only [Function.comp_def, Complex.ofRealCLM_apply] at h
  unfold Db W turn
  rw [h.fderiv]
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
  ring

private theorem db_congr {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) :
    Db f z = Db g z := by
  unfold Db W
  rw [h.fderiv_eq]

namespace Chart
variable {Ω : Set ℂ} {p : ℂ} {μ : ℝ} {u : ℂ → ℝ} (c : Chart Ω p)

/-- Differentiating the first-order identity avoids any third derivative
of the physical eigenfunction. -/
theorem F_pde (a : Mode Ω u μ) (z : ℂ) (hz : z ∈ B) :
    DifferentiableAt ℝ (D (c.F u)) z ∧
    Db (D (c.F u)) z = -(c.m μ z : ℂ) * c.F u z := by
  let U : ℂ → ℂ := fun y => (u y : ℂ)
  let k := I/2 * (-(μ : ℂ))
  have hu := (a.smooth.contDiffAt (a.op.mem_nhds (c.onto.mapsTo hz))).differentiableAt
    (by norm_num)
  have hU : DifferentiableAt ℝ U (c.φ z) := ofRealCLM.differentiableAt.comp _ hu
  have hp := c.hol_at hz
  have hdp := (c.hol.deriv Bopen).differentiableAt (Bopen.mem_nhds hz)
  have hk : DifferentiableAt ℝ (fun _ : ℂ => k) z := differentiableAt_const _
  have hUc := hU.comp z (hp.restrictScalars ℝ)
  have he : D (c.F u) =ᶠ[𝓝 z] (fun y => k * (U ∘ c.φ) y * deriv c.φ y) := by
    filter_upwards [Bopen.mem_nhds hz] with y hy
    rw [(c.F_formula a hy).2, ofReal_mul, ofReal_neg]
    dsimp [k, U]
    ring
  refine ⟨((hk.mul hUc).mul (hdp.restrictScalars ℝ)).congr_of_eventuallyEq he, ?_⟩
  have hb := Db_comp hU hp
  have hc := holomorphic_bar_derivative hdp
  have ht : I * Db U (c.φ z) = turn u (c.φ z) / 2 := Db_real_turn hu
  rw [db_congr he]
  unfold Db at hb hc ht ⊢
  rw [w_mul _ (hk.mul hUc) (hdp.restrictScalars ℝ), w_mul _ hk hUc,
    w_const, zero_mul, zero_add, hb, hc, mul_zero, add_zero]
  calc
    _ = -(μ : ℂ) / 2 * (I * W I U (c.φ z)) *
        (deriv c.φ z * conj (deriv c.φ z)) := by unfold k; ring
    _ = _ := by
      rw [ht, mul_conj, m, Complex.sq_norm, ofReal_mul, ofReal_div, ofReal_ofNat]
      unfold F
      rw [Function.comp_apply]
      ring

private theorem wave_D_diff (μ : ℝ) (z : ℂ) (hz : z ∈ B) :
    DifferentiableAt ℝ (D (wave μ c.φ p)) z := by
  have he : D (wave μ c.φ p) =ᶠ[𝓝 z] dwave μ c.φ p := by
    filter_upwards [Bopen.mem_nhds hz] with y hy
    exact wave_derivative (c.hol_at hy) μ p
  have hdp := ((c.hol.deriv Bopen).differentiableAt (Bopen.mem_nhds hz)).restrictScalars ℝ
  have hd : DifferentiableAt ℝ (dwave μ c.φ p) z :=
    ((hdp.const_mul _).mul_const _).mul (wave_diff (c.hol_at hz) μ p)
  exact hd.congr_of_eventuallyEq he

private theorem residual_D_local (a : Mode Ω u μ) (z : ℂ) (hz : z ∈ B) :
    D (c.residual u μ) =ᶠ[𝓝 z] fun y => D (c.F u) y - turn u p * D (wave μ c.φ p) y := by
  filter_upwards [Bopen.mem_nhds hz] with y hy
  rw [c.res_D a hy, wave_derivative (c.hol_at hy)]

theorem residual_D_diff (a : Mode Ω u μ) (z : ℂ) (hz : z ∈ B) :
    DifferentiableAt ℝ (D (c.residual u μ)) z :=
  ((c.F_pde a z hz).1.sub ((c.wave_D_diff μ z hz).const_mul _)).congr_of_eventuallyEq
    (c.residual_D_local a z hz)

/-- The uncorrected rotated gradient and the normalized plane wave
satisfy the same equation, so their residual has exactly the given force. -/
theorem residual_pde (a : Mode Ω u μ) (z : ℂ) (hz : z ∈ B) :
    Db (D (c.residual u μ)) z = c.source u μ z := by
  have hf := c.F_pde a z hz
  have hw := c.wave_D_diff μ z hz
  have he : Db (D (wave μ c.φ p)) z = -(c.m μ z : ℂ) * wave μ c.φ p z := by
    have h := wave_pde (m := c.m μ) a.pos c.hol (fun _ _ => rfl) hz p
    rw [neg_mul, ← h, neg_neg]
  have hf' := hf.2
  rw [db_congr (c.residual_D_local a z hz)]
  unfold Db at hf' he ⊢
  rw [w_sub I hf.1 (hw.const_mul _), w_mul I (differentiableAt_const _) hw,
    w_const, zero_mul, zero_add, he, hf']
  unfold source force residual
  ring

end Chart
end
end HotSpots.Physical



namespace HotSpots.Physical
open Complex Set Filter Wirtinger
open scoped Topology ComplexConjugate ContDiff
noncomputable section

/-- The real-linear one-form f dz + g d z̄. -/
def form (f g : ℂ → ℂ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  ContinuousLinearMap.mul ℝ ℂ (f z) +
    (ContinuousLinearMap.mul ℝ ℂ (g z)).comp conjCLE.toContinuousLinearMap

theorem form_apply (f g : ℂ → ℂ) (z v : ℂ) :
    form f g z v = v*f z + conj v*g z := by
  change f z * v + g z * conj v = _
  ring

theorem form_smooth {f g : ℂ → ℂ} (hf : ContDiffOn ℝ 1 f B)
    (hg : ContDiffOn ℝ 1 g B) : ContDiffOn ℝ 1 (form f g) B := by
  have h : ContDiff ℝ 1 (ContinuousLinearMap.mul ℝ ℂ) :=
    (ContinuousLinearMap.mul ℝ ℂ).contDiff
  exact (h.comp_contDiffOn hf).add ((h.comp_contDiffOn hg).clm_comp contDiffOn_const)

theorem form_diff {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    DifferentiableAt ℝ (form f g) z := by
  have h : Differentiable ℝ (ContinuousLinearMap.mul ℝ ℂ) :=
    (ContinuousLinearMap.mul ℝ ℂ).differentiable
  exact ((h _).comp z hf).add (((h _).comp z hg).clm_comp (differentiableAt_const _))

theorem form_deriv {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (v w : ℂ) :
    fderiv ℝ (form f g) z v w = w * fderiv ℝ f z v + conj w * fderiv ℝ g z v := by
  have h := fderiv_clm_apply (form_diff hf hg) (differentiableAt_const w)
  simp only [form_apply] at h
  rw [fderiv_add (hf.const_mul w) (hg.const_mul (conj w)), fderiv_const_mul hf,
      fderiv_const_mul hg] at h
  have hh := DFunLike.congr_fun h v
  simpa using hh.symm

/-- Cartesian and Wirtinger descriptions of the same real derivative. -/
theorem wirtinger_decomp (f : ℂ → ℂ) (z v : ℂ) :
    fderiv ℝ f z v = v * D f z + conj v * Db f z := by
  have he : v = v.re • (1:ℂ) + v.im • I := by simp [Complex.real_smul]
  conv => lhs; rw [he,map_add,map_smul,map_smul]
  conv => rhs; rw [← re_add_im v]
  simp only [Complex.real_smul, map_add, map_mul, conj_ofReal, conj_I, D, Db, W]
  linear_combination (v.im : ℂ) * fderiv ℝ f z I * Complex.I_sq

theorem form_symm {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z)
    (he : Wirtinger.Db f z = Wirtinger.D g z) :
    ∀ v w : ℂ, fderiv ℝ (form f g) z v w = fderiv ℝ (form f g) z w v := by
  intro v w
  rw [form_deriv hf hg,form_deriv hf hg,wirtinger_decomp f,wirtinger_decomp f,
      wirtinger_decomp g,wirtinger_decomp g,he]
  ring

theorem form_components {S f g : ℂ → ℂ} {z : ℂ}
    (h : fderiv ℝ S z = form f g z) : D S z = f z ∧ Db S z = g z := by
  simp only [D,Db,W,h,form_apply,map_one,conj_I]
  constructor <;> ring_nf <;> rw [I_sq] <;> ring

end
end HotSpots.Physical


namespace HotSpots.Physical
open MeasureTheory Complex Set Metric Transfer Interior Filter
open scoped Topology ComplexConjugate
noncomputable section

open Wirtinger Wave3

namespace Chart
variable {Ω : Set ℂ} {p : ℂ} {μ : ℝ} {u : ℂ → ℝ} (c : Chart Ω p)

theorem C1_res (a : Mode Ω u μ) : ContDiffOn ℝ 1 (D (c.residual u μ)) B := by
  have hc : ContDiffOn ℝ 1 c.φ B := (c.hol.contDiffOn Bopen).restrict_scalars ℝ
  have hd : ContDiffOn ℝ 1 (deriv c.φ) B :=
    ((c.hol.deriv Bopen).contDiffOn Bopen).restrict_scalars ℝ
  have hu := (a.smooth.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).comp hc c.onto.mapsTo
  have hw : ContDiffOn ℝ 1 (wave μ c.φ p) B := by
    unfold wave
    exact ((ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_const.mul
      (reCLM.contDiff.comp_contDiffOn (hc.sub contDiffOn_const)))).mul contDiffOn_const).cexp
  have hf : ContDiffOn ℝ 1 (fun z => I/2 * ((-μ*u (c.φ z) : ℝ) : ℂ) * deriv c.φ z) B :=
    (contDiffOn_const.mul (ofRealCLM.contDiff.comp_contDiffOn
      (contDiffOn_const.mul hu))).mul hd
  have ht : ContDiffOn ℝ 1 (dwave μ c.φ p) B :=
    ((contDiffOn_const.mul hd).mul contDiffOn_const).mul hw
  apply (hf.sub ((contDiffOn_const (c:=turn u p)).mul ht)).congr
  intro z hz
  rw [c.res_D a hz,(c.F_formula a hz).2]

end Chart
end
end HotSpots.Physical




namespace HotSpots.Spectral3

open MeasureTheory Set Filter Metric HotSpots.Flux HotSpots.Flux.Plane
open scoped InnerProductSpace
noncomputable section

def g (t : ℝ) : ℝ := if t ≤ 1 then t-t^3/3 else 2/3
def k (t : ℝ) : ℝ := if t ≤ 1 then 2-8/3*t^2+10/9*t^4 else 4/(9*t^2)

theorem disk_area (a : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    volume.real (closedBall a R) = R^2 * Real.pi := by
  rw [measureReal_def,Complex.volume_closedBall,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hR,ENNReal.coe_toReal,NNReal.coe_real_pi]

theorem radial (a : ℂ) {R : ℝ} (hR : 0 < R) (p : ℝ → ℝ) :
    (∫ z in closedBall a R, p (‖z-a‖/R)) =
      2 * (R^2 * Real.pi) * ∫ t in (0:ℝ)..1, t*p t := by
  let F : ℝ → ℝ := (Iic R).indicator (fun r => p (r/R))
  have hu : volume.real (ball (0:ℂ) 1) = Real.pi := by
    rw [measureReal_def,Complex.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_pow,
      ENNReal.toReal_ofReal zero_le_one,ENNReal.coe_toReal,NNReal.coe_real_pi,one_pow,one_mul]
  have h := integral_fun_norm_addHaar (volume : Measure ℂ) F
  rw [Complex.finrank_real_complex,hu] at h
  have hleft : (∫ z in closedBall a R, p (‖z-a‖/R)) = ∫ z : ℂ, F ‖z‖ := by
    rw [← integral_indicator isClosed_closedBall.measurableSet,
      ← integral_sub_right_eq_self (fun z : ℂ => F ‖z‖) a]
    apply integral_congr_ae
    refine Eventually.of_forall fun z => ?_
    simp [F,indicator,mem_closedBall,dist_eq_norm]
  have hright : (∫ y in Ioi (0:ℝ), y ^ (2-1:ℕ) • F y) =
      R^2 * ∫ t in (0:ℝ)..1, t*p t := by
    have he : (fun y : ℝ => y ^ (2-1:ℕ) • F y) =
        (Iic R).indicator (fun r => R * ((r/R)*p (r/R))) := by
      funext y
      by_cases hy : y ≤ R
      · simp only [F,indicator_of_mem (show y ∈ Iic R from hy),Nat.reduceSub,pow_one,smul_eq_mul]
        field_simp
      · simp [F,indicator,hy]
    rw [he,setIntegral_indicator measurableSet_Iic]
    change (∫ y in Ioc (0:ℝ) R, R * ((y/R)*p (y/R))) = _
    rw [← intervalIntegral.integral_of_le hR.le,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_div (fun t => t*p t) hR.ne',zero_div,div_self hR.ne',
      smul_eq_mul]
    ring
  rw [hleft,h,hright,smul_eq_mul,nsmul_eq_mul]
  norm_num
  ring

private theorem disk_num (a : ℂ) {R : ℝ} (hR : 0 < R) :
    (∫ z in closedBall a R, 2-8/3*(‖z-a‖/R)^2+10/9*(‖z-a‖/R)^4) =
      (R^2 * Real.pi) * (28/27) := by
  rw [radial a hR (fun t => 2-8/3*t^2+10/9*t^4)]
  have h : (fun t : ℝ => t*(2-8/3*t^2+10/9*t^4)) =
      (fun t => 2*t^1 + (-8/3)*t^3 + (10/9)*t^5) := by funext t; ring
  rw [h,intervalIntegral.integral_add,intervalIntegral.integral_add]
  · simp only [intervalIntegral.integral_const_mul,integral_pow]
    norm_num
    ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

private theorem disk_den (a : ℂ) {R : ℝ} (hR : 0 < R) :
    (∫ z in closedBall a R, (‖z-a‖/R-(‖z-a‖/R)^3/3)^2) =
      (R^2 * Real.pi) * (11/36) := by
  rw [radial a hR (fun t => (t-t^3/3)^2)]
  have h : (fun t : ℝ => t*(t-t^3/3)^2) =
      (fun t => 1*t^3 + (-2/3)*t^5 + (1/9)*t^7) := by funext t; ring
  rw [h,intervalIntegral.integral_add,intervalIntegral.integral_add]
  · simp only [intervalIntegral.integral_const_mul,integral_pow]
    norm_num
    ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- Equal-area comparison with a centered disk. Only the change of sign
of the deviation from the boundary value is needed. -/
private theorem replace_domain {Ω : Set ℂ} (hm : MeasurableSet Ω) {a : ℂ} {R : ℝ}
    (hR : 0 < R) (harea : volume.real Ω = R^2 * Real.pi)
    {f p : ℂ → ℝ} (hi : IntegrableOn f Ω) (hp : Continuous p) (c : ℝ)
    (hin : ∀ z ∈ closedBall a R, f z = p z ∧ c ≤ p z)
    (hout : ∀ z ∉ closedBall a R, f z ≤ c) :
    (∫ z in Ω, f z) ≤ ∫ z in closedBall a R, p z := by
  have hfin : volume Ω < ⊤ := by
    by_contra! hh
    rw [measureReal_def,top_unique hh,ENNReal.toReal_top] at harea
    exact (show 0 < R^2 * Real.pi by positivity).ne harea
  have ic : IntegrableOn (fun _ => c) Ω := integrableOn_const.mpr (Or.inr hfin)
  have ib : IntegrableOn (fun _ => c) (closedBall a R) :=
    integrableOn_const.mpr (Or.inr measure_closedBall_lt_top)
  have ip : IntegrableOn p (closedBall a R) :=
    hp.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hcmp : (∫ z in Ω, f z - c) ≤ ∫ z in closedBall a R, p z - c := by
    rw [← integral_indicator hm, ← integral_indicator isClosed_closedBall.measurableSet]
    apply integral_mono_ae ((integrable_indicator_iff hm).mpr (hi.sub ic))
      ((integrable_indicator_iff isClosed_closedBall.measurableSet).mpr (ip.sub ib))
    refine Eventually.of_forall fun z => ?_
    by_cases hb : z ∈ closedBall a R
    · obtain ⟨h1,h2⟩ := hin z hb
      by_cases hz : z ∈ Ω <;> simp [hb,hz,h1,h2]
    · by_cases hz : z ∈ Ω
      · simp [hb,hz,hout z hb]
      · simp [hb,hz]
  rw [integral_sub hi ic,integral_sub ip ib,setIntegral_const,setIntegral_const,harea,
    disk_area a hR.le] at hcmp
  exact (sub_le_sub_iff_right _).mp hcmp

theorem numerator {Ω : Set ℂ} (hm : MeasurableSet Ω) {a : ℂ} {R : ℝ}
    (hR : 0 < R) (harea : volume.real Ω = R^2 * Real.pi)
    (hi : IntegrableOn (fun z => k (‖z-a‖/R)) Ω) :
    (∫ z in Ω, k (‖z-a‖/R)) ≤ (R^2 * Real.pi) * (28/27) := by
  rw [← disk_num a hR]
  apply replace_domain hm hR harea hi (by fun_prop) (4/9)
  · intro z hz
    have h : ‖z-a‖/R ≤ 1 := (div_le_one hR).mpr (by simpa [dist_eq_norm] using hz)
    have h0 : 0 ≤ ‖z-a‖/R := by positivity
    refine ⟨if_pos h,?_⟩
    have h1 : (‖z-a‖/R)^2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (1-(‖z-a‖/R)^2)]
  · intro z hz
    have h : ¬ ‖z-a‖/R ≤ 1 := by simpa [div_le_one hR,dist_eq_norm] using hz
    rw [k,if_neg h]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)

theorem denominator {Ω : Set ℂ} (hm : MeasurableSet Ω) {a : ℂ} {R : ℝ}
    (hR : 0 < R) (harea : volume.real Ω = R^2 * Real.pi)
    (hi : IntegrableOn (fun z => (g (‖z-a‖/R))^2) Ω) :
    (R^2 * Real.pi) * (11/36) ≤ ∫ z in Ω, (g (‖z-a‖/R))^2 := by
  rw [← disk_den a hR, ← neg_le_neg_iff, ← integral_neg, ← integral_neg]
  apply replace_domain hm hR harea hi.neg (by fun_prop) (-(4/9))
  · intro z hz
    have h : ‖z-a‖/R ≤ 1 := (div_le_one hR).mpr (by simpa [dist_eq_norm] using hz)
    have h0 : 0 ≤ ‖z-a‖/R := by positivity
    change -(g (‖z-a‖/R))^2 = _ ∧ _
    rw [g,if_pos h]
    refine ⟨rfl,?_⟩
    set t := ‖z-a‖/R
    have h1 : t^2 ≤ 1 := by nlinarith
    have h2 : 0 ≤ t-t^3/3 := by nlinarith [mul_le_mul_of_nonneg_left h1 h0]
    have h3 : t-t^3/3 ≤ 2/3 := by
      nlinarith [mul_nonneg (sq_nonneg (t-1)) (show 0 ≤ t+2 by linarith)]
    nlinarith
  · intro z hz
    have h : ¬ ‖z-a‖/R ≤ 1 := by simpa [div_le_one hR,dist_eq_norm] using hz
    change -(g (‖z-a‖/R))^2 ≤ _
    rw [g,if_neg h]
    norm_num

/-- Two centered trials in the actual distributional Neumann graph.
The last two fields are pointwise sum-of-squares formulas. -/
structure Trials (Ω : Set ℂ) (e : Scalar (volume.restrict Ω)) where
  a : ℂ
  R : ℝ
  pos : 0 < R
  area : volume.real Ω = R^2 * Real.pi
  x : Pair (volume.restrict Ω)
  y : Pair (volume.restrict Ω)
  hx : x ∈ fullGraph Ω (volume.restrict Ω)
  hy : y ∈ fullGraph Ω (volume.restrict Ω)
  mx : ⟪x.1,e⟫_ℝ = 0
  my : ⟪y.1,e⟫_ℝ = 0
  value : ∀ᵐ z ∂volume.restrict Ω, ‖x.1 z‖^2 + ‖y.1 z‖^2 = (g (‖z-a‖/R))^2
  energy : ∀ᵐ z ∂volume.restrict Ω, R^2*(‖x.2 z‖^2 + ‖y.2 z‖^2) = k (‖z-a‖/R)

private theorem lp_integral {ν : Measure ℂ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x y : Lp E 2 ν) :
    Integrable (fun z => ‖x z‖^2 + ‖y z‖^2) ν ∧
    (∫ z, ‖x z‖^2 + ‖y z‖^2 ∂ν) = ‖x‖^2 + ‖y‖^2 := by
  have h (u : Lp E 2 ν) := (memLp_two_iff_integrable_sq_norm (Lp.memLp u).1).mp (Lp.memLp u)
  refine ⟨(h x).add (h y),?_⟩
  rw [integral_add (h x) (h y), ← real_inner_self_eq_norm_sq x, ← real_inner_self_eq_norm_sq y,
    L2.inner_def,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

theorem area_estimate {Ω : Set ℂ} {e : Scalar (volume.restrict Ω)} {μ : ℝ}
    (hm : MeasurableSet Ω) (hμ : 0 ≤ μ)
    (gap : MeanZeroBound (fullGraph Ω (volume.restrict Ω)) e μ)
    (q : Trials Ω e) : μ * volume.real Ω ≤ 112/33 * Real.pi := by
  obtain ⟨iv,ev⟩ := lp_integral q.x.1 q.y.1
  obtain ⟨id,ed⟩ := lp_integral q.x.2 q.y.2
  have h1 := denominator hm q.pos q.area (iv.congr q.value)
  have h2 := numerator hm q.pos q.area ((id.const_mul (q.R^2)).congr q.energy)
  rw [← integral_congr_ae q.value,ev] at h1
  rw [← integral_congr_ae q.energy,integral_const_mul,ed] at h2
  have h3 := add_le_add (gap q.x q.hx q.mx) (gap q.y q.hy q.my)
  rw [← mul_add] at h3
  have h4 := (mul_le_mul_of_nonneg_left h1 hμ).trans h3
  have h5 := (mul_le_mul_of_nonneg_left h4 (sq_nonneg q.R)).trans h2
  rw [q.area]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos q.pos)
  linarith only [h5]

end
end HotSpots.Spectral3



namespace HotSpots.Spectral3
open MeasureTheory Set Filter Metric Complex HotSpots.Flux HotSpots.Flux.Plane
open scoped InnerProductSpace Topology ContDiff
noncomputable section

def H (s : ℝ) := if s ≤ 1 then 1-s/3 else 2/(3*Real.sqrt s)
def H' (s : ℝ) := -1/(3*Real.sqrt (max 1 s)^3)

theorem H_deriv (s : ℝ) : HasDerivAt H (H' s) s := by
  have hi : ∀ x ≤ (1:ℝ), H x = 1-x/3 := fun x h => if_pos h
  have ho : ∀ x ≥ (1:ℝ), H x = 2/(3*Real.sqrt x) := by
    intro x h
    rcases eq_or_lt_of_le h with rfl|hx
    · norm_num [H]
    exact if_neg (not_le.mpr hx)
  have h1 (t : ℝ) (ht : t ≤ 1) :
      HasDerivAt (fun u : ℝ => 1-u/3) (H' t) t := by
    simpa [H',max_eq_left ht,neg_div] using ((hasDerivAt_id' t).div_const 3).const_sub 1
  have h2 (t : ℝ) (ht : 1 ≤ t) :
      HasDerivAt (fun u : ℝ => 2/(3*Real.sqrt u)) (H' t) t := by
    have h : 0 < t := by linarith
    have hr : 0 < Real.sqrt t := by positivity
    convert (hasDerivAt_const t (2:ℝ)).div ((Real.hasDerivAt_sqrt h.ne').const_mul 3)
      (by positivity : 3*Real.sqrt t ≠ 0) using 1
    unfold H'
    rw [max_eq_right ht]
    field_simp
    ring
  rcases lt_trichotomy s 1 with h|rfl|h
  · exact (h1 s h.le).congr_of_eventuallyEq ((gt_mem_nhds h : ∀ᶠ u in 𝓝 s, u < 1).mono
      fun u hu => hi u hu.le)
  · rw [← hasDerivWithinAt_univ,← Iic_union_Ici (a := (1:ℝ))]
    exact ((h1 1 le_rfl).hasDerivWithinAt.congr hi (hi 1 le_rfl)).union
      ((h2 1 le_rfl).hasDerivWithinAt.congr ho (ho 1 le_rfl))
  · exact (h2 s h.le).congr_of_eventuallyEq ((lt_mem_nhds h : ∀ᶠ u in 𝓝 s, 1 < u).mono
      fun u hu => ho u hu.le)

theorem H_smooth : ContDiff ℝ 1 H := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s => (H_deriv s).differentiableAt,?_⟩
  rw [show deriv H = H' from funext fun t => (H_deriv t).deriv]
  unfold H'
  exact continuous_const.div (continuous_const.mul ((continuous_const.max continuous_id).sqrt.pow 3))
    (by intro s; have : 0 < max (1:ℝ) s := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        change 3 * Real.sqrt (max 1 s)^3 ≠ 0
        positivity)

def coord (L : ℂ →L[ℝ] ℝ) (a : ℂ) (R : ℝ) (z : ℂ) := (L z - L a) * R⁻¹
def rho (a : ℂ) (R : ℝ) (z : ℂ) := coord reCLM a R z ^ 2 + coord imCLM a R z ^ 2
def trial (L : ℂ →L[ℝ] ℝ) (a : ℂ) (R : ℝ) (z : ℂ) := coord L a R z * H (rho a R z)

theorem trial_smooth (L : ℂ →L[ℝ] ℝ) (a : ℂ) (R : ℝ) :
    ContDiff ℝ 1 (trial L a R) := by
  have h (M : ℂ →L[ℝ] ℝ) : ContDiff ℝ 1 (coord M a R) :=
    (M.contDiff.sub contDiff_const).mul contDiff_const
  exact (h L).mul (H_smooth.comp (((h reCLM).pow 2).add ((h imCLM).pow 2)))

theorem trial_diff (L : ℂ →L[ℝ] ℝ) (a : ℂ) {R : ℝ} (hR : 0 < R) (v z : ℂ) :
    R * dir (trial L a R) v z =
      L v * H (rho a R z) + coord L a R z * (2*H' (rho a R z) *
        (coord reCLM a R z*v.re + coord imCLM a R z*v.im)) := by
  have h (M : ℂ →L[ℝ] ℝ) : HasFDerivAt (coord M a R) (R⁻¹ • M) z := by
    convert (M.hasFDerivAt (x:=z) |>.sub_const (M a)).mul (hasFDerivAt_const R⁻¹ z) using 1
    simp
  have hd := ((h reCLM).mul (h reCLM)).add ((h imCLM).mul (h imCLM))
  simp only [← sq] at hd
  have he := (h L).mul ((H_deriv _).comp_hasFDerivAt z hd)
  simp only [Function.comp_apply] at he
  unfold dir trial rho
  rw [he.fderiv]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_eq_mul,
    reCLM_apply, imCLM_apply, Function.comp_apply]
  field_simp
  ring

theorem rho_eq (a : ℂ) (R : ℝ) (z : ℂ) : rho a R z = (‖z-a‖/R)^2 := by
  simp only [rho,coord,div_pow,Complex.sq_norm,normSq_apply,sub_re,sub_im,reCLM_apply,imCLM_apply]
  ring

theorem profiles {t : ℝ} (ht : 0 ≤ t) :
    t^2 * H (t^2)^2 = (g t)^2 ∧
    H (t^2)^2 + (H (t^2)+2*t^2*H' (t^2))^2 = k t := by
  by_cases h : t ≤ 1
  · have h1 : t^2 ≤ 1 := by nlinarith
    simp only [H,H',g,k,if_pos h1,if_pos h,max_eq_left h1,Real.sqrt_one]
    constructor <;> ring
  · have h1 : ¬ t^2 ≤ 1 := by nlinarith
    have hp : 0 < t := by linarith
    simp only [H,H',g,k,if_neg h1,if_neg h,max_eq_right (lt_of_not_ge h1).le,
      Real.sqrt_sq ht]
    constructor <;> field_simp <;> ring

def gradient (f : ℂ → ℝ) (z : ℂ) : ℂ := (dir f 1 z : ℂ) + I * (dir f I z : ℂ)

private theorem grad_sq (f : ℂ → ℝ) (z : ℂ) (R : ℝ) :
    R^2*‖gradient f z‖^2 = (R*dir f 1 z)^2 + (R*dir f I z)^2 := by
  rw [← real_inner_self_eq_norm_sq,gradient,real_coordinates]
  ring

theorem value_sum (a : ℂ) {R : ℝ} (hR : 0 < R) (z : ℂ) :
    ‖trial reCLM a R z‖^2 + ‖trial imCLM a R z‖^2 = (g (‖z-a‖/R))^2 := by
  have h := (profiles (show 0 ≤ ‖z-a‖/R by positivity)).1
  rw [← rho_eq] at h
  rw [← h,trial,trial,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  unfold rho
  ring

theorem energy_sum (a : ℂ) {R : ℝ} (hR : 0 < R) (z : ℂ) :
    R^2*(‖gradient (trial reCLM a R) z‖^2 + ‖gradient (trial imCLM a R) z‖^2)
      = k (‖z-a‖/R) := by
  have h := (profiles (show 0 ≤ ‖z-a‖/R by positivity)).2
  rw [← rho_eq] at h
  rw [← h,mul_add,grad_sq,grad_sq]
  simp only [trial_diff _ _ hR,reCLM_apply,imCLM_apply,one_re,one_im,I_re,I_im]
  unfold rho
  ring

private theorem profile_bounds {t : ℝ} (ht : 0 ≤ t) : (g t)^2 ≤ 1 ∧ k t ≤ 2 := by
  by_cases h : t ≤ 1
  · rw [g,if_pos h,k,if_pos h]
    have h1 : t^2 ≤ 1 := by nlinarith
    have h2 : 0 ≤ t-t^3/3 := by nlinarith [mul_le_mul_of_nonneg_left h1 ht]
    have h3 : t-t^3/3 ≤ 1 := by nlinarith [pow_nonneg ht 3]
    constructor
    · nlinarith
    · nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg t)]
  · rw [g,if_neg h,k,if_neg h]
    have h1 : 1 < t := lt_of_not_ge h
    constructor
    · norm_num
    · rw [div_le_iff₀ (by positivity : 0 < 9*t^2)]
      nlinarith

private theorem graph_pair {Ω : Set ℂ} (hf : volume Ω ≠ ⊤) {f : ℂ → ℝ}
    (hc : ContDiff ℝ 1 f) (hb : ∀ z, ‖f z‖^2 ≤ 1)
    {R : ℝ} (hR : 0 < R) (hd : ∀ z, R^2 * ‖gradient f z‖^2 ≤ 2) :
    ∃ q ∈ fullGraph Ω (volume.restrict Ω),
      (∀ᵐ z ∂volume.restrict Ω, q.1 z = f z) ∧
      (∀ᵐ z ∂volume.restrict Ω, q.2 z = gradient f z) := by
  let ν := volume.restrict Ω
  haveI : IsFiniteMeasure ν :=
    ⟨by unfold ν; rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hf⟩
  have h1 : MemLp f 2 ν := MemLp.of_bound hc.continuous.aestronglyMeasurable 1
    (Eventually.of_forall fun z => by nlinarith [hb z])
  have hdir (v : ℂ) : Continuous (dir f v) :=
    (hc.continuous_fderiv le_rfl).clm_apply continuous_const
  have hg : Continuous (gradient f) := (continuous_ofReal.comp (hdir 1)).add
    (continuous_const.mul (continuous_ofReal.comp (hdir I)))
  have h2 : MemLp (gradient f) 2 ν := by
    apply MemLp.of_bound hg.aestronglyMeasurable (2/R)
    refine Eventually.of_forall fun z => ?_
    rw [le_div_iff₀ hR]
    have h : (‖gradient f z‖*R)^2 ≤ 2 := by rw [mul_pow,mul_comm]; exact hd z
    nlinarith
  let q : Pair ν := (h1.toLp f, h2.toLp (gradient f))
  have hq1 : ∀ᵐ z ∂ν, q.1 z = f z := h1.coeFn_toLp
  have hq2 : ∀ᵐ z ∂ν, q.2 z = gradient f z := h2.coeFn_toLp
  exact ⟨q,smooth_full_graph hc hq1 hq2,hq1,hq2⟩

/-- A common zero of the two explicit coordinate integrals suffices.
The graph conditions, coordinate energies and measurability are proved here. -/
theorem area_of_center {Ω : Set ℂ} {e : Scalar (volume.restrict Ω)} {μ : ℝ}
    (hm : MeasurableSet Ω) (hf : volume Ω ≠ ⊤) (hμ : 0 ≤ μ)
    (gap : MeanZeroBound (fullGraph Ω (volume.restrict Ω)) e μ)
    (he : ∀ᵐ z ∂volume.restrict Ω, e z = 1)
    {a : ℂ} {R : ℝ} (hR : 0 < R) (harea : volume.real Ω = R^2 * Real.pi)
    (hx : (∫ z in Ω, trial reCLM a R z) = 0)
    (hy : (∫ z in Ω, trial imCLM a R z) = 0) :
    μ * volume.real Ω ≤ 112/33 * Real.pi := by
  let f := trial reCLM a R
  let l := trial imCLM a R
  have hb (z : ℂ) : ‖f z‖^2 + ‖l z‖^2 ≤ 1 :=
    (value_sum a hR z).trans_le (profile_bounds (by positivity)).1
  have hd (z : ℂ) : R^2*‖gradient f z‖^2 + R^2*‖gradient l z‖^2 ≤ 2 := by
    rw [← mul_add]
    exact (energy_sum a hR z).trans_le (profile_bounds (by positivity)).2
  obtain ⟨x,hxf,hx1,hx2⟩ := graph_pair hf (trial_smooth reCLM a R)
    (fun z => (le_add_of_nonneg_right (sq_nonneg _)).trans (hb z))
    hR (fun z => (le_add_of_nonneg_right (by positivity)).trans (hd z))
  obtain ⟨y,hyf,hy1,hy2⟩ := graph_pair hf (trial_smooth imCLM a R)
    (fun z => (le_add_of_nonneg_left (sq_nonneg _)).trans (hb z))
    hR (fun z => (le_add_of_nonneg_left (by positivity)).trans (hd z))
  apply area_estimate hm hμ gap
  refine ⟨a,R,hR,harea,x,y,hxf,hyf,?_,?_,?_,?_⟩
  · rw [L2.inner_def,← hx]
    apply integral_congr_ae
    filter_upwards [he,hx1] with z hz h
    rw [real_scalar_inner,hz,h,mul_one]
  · rw [L2.inner_def,← hy]
    apply integral_congr_ae
    filter_upwards [he,hy1] with z hz h
    rw [real_scalar_inner,hz,h,mul_one]
  · filter_upwards [hx1,hy1] with z h j
    rw [h,j,value_sum a hR]
  · filter_upwards [hx2,hy2] with z h j
    rw [h,j,energy_sum a hR]

end
end HotSpots.Spectral3



namespace HotSpots.Physical
open Complex Set
open scoped ComplexConjugate
noncomputable section

theorem neg_mem_B {a : ℂ} (ha : a ∈ B) : -a ∈ B := by
  change ‖-a‖ < 1
  rwa [norm_neg]

theorem shift_inverse {a z : ℂ} (ha : a ∈ B) (hz : z ∈ B) :
    shift (-a) (shift a z) = z := by
  rw [shift, div_eq_iff (denom (neg_mem_B ha) (shift_maps ha hz)), shift, map_neg]
  field_simp [denom ha hz]
  ring

theorem shift_inverse_right {a z : ℂ} (ha : a ∈ B) (hz : z ∈ B) :
    shift a (shift (-a) z) = z := by
  simpa only [neg_neg] using shift_inverse (neg_mem_B ha) hz

theorem shift_bij {a : ℂ} (ha : a ∈ B) : BijOn (shift a) B B := by
  refine ⟨shift_maps ha, shift_inj ha, ?_⟩
  intro z hz
  exact ⟨shift (-a) z, shift_maps (neg_mem_B ha) hz, shift_inverse_right ha hz⟩

namespace Chart
variable {Ω : Set ℂ} {p : ℂ} (c : Chart Ω p)

theorem inverse_maps : MapsTo c.h Ω B := by
  intro x hx
  obtain ⟨z, hz, rfl⟩ := c.onto.surjOn hx
  rwa [c.inverse.1 hz]

/-- Precompose the original chart with the disk automorphism sending
zero to the inverse image of the new center. -/
def recenter (x : ℂ) (hx : x ∈ Ω) : Chart Ω x := by
  have ha := c.inverse_maps hx
  refine {
    φ := c.φ ∘ shift (c.h x)
    h := shift (-(c.h x)) ∘ c.h
    onto := c.onto.comp (shift_bij ha)
    hol := c.hol.comp (shift_hol ha) (shift_maps ha)
    inverse := ?_
    holo := (shift_hol (neg_mem_B ha)).comp c.holo c.inverse_maps
    center := ?_ }
  · constructor
    · intro z hz
      rw [Function.comp_apply, Function.comp_apply, c.inverse.1 (shift_maps ha hz)]
      exact shift_inverse ha hz
    · intro y hy
      rw [Function.comp_apply, Function.comp_apply, shift_inverse_right ha (c.inverse_maps hy)]
      exact c.inverse.2 hy
  · rw [Function.comp_apply, shift_center]
    exact c.inverse.2 hx

end Chart
end
end HotSpots.Physical


namespace HotSpots.Physical
open MeasureTheory Complex Set Metric Transfer Interior Filter
open scoped Topology ComplexConjugate
noncomputable section

namespace Radial
abbrev Form := ℂ → ℂ →L[ℝ] ℂ
def path (L : Form) (x : ℂ) := ∫ t in (0:ℝ)..1, L (t • x) x
def delta (L : Form) (x : ℂ) (t : ℝ) :=
  t • fderiv ℝ L (t • x) x + L (t • x)

variable {L : Form}

theorem inside {x : ℂ} {t : ℝ} (hx : x ∈ B) (ht : t ∈ Icc (0:ℝ) 1) : t • x ∈ B := by
  change ‖t • x‖ < 1
  rw [norm_smul,Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg x) ht.2).trans_lt hx

theorem ray_diff (hl : ContDiffOn ℝ 1 L B) {x : ℂ} {t : ℝ} (hx : x ∈ B)
    (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun s : ℝ => s • L (s • x)) (delta L x t) t := by
  have hd := (hl.differentiableOn le_rfl).differentiableAt (Bopen.mem_nhds (inside hx ht))
  have he : HasDerivAt (fun r : ℝ => r • x) x t := by
    simpa using (hasDerivAt_id' t).smul_const x
  simpa only [Function.comp_def,one_smul,delta] using
    (hasDerivAt_id' t).smul (hd.hasFDerivAt.comp_hasDerivAt t he)

def Closed (L : Form) := ∀ z ∈ B, ∀ v w : ℂ,
  fderiv ℝ L z v w = fderiv ℝ L z w v

theorem space_diff (hl : ContDiffOn ℝ 1 L B) (hcl : Closed L)
    {x : ℂ} {t : ℝ} (hx : x ∈ B) (ht : t ∈ Icc (0:ℝ) 1) :
    HasFDerivAt (fun z : ℂ => L (t • z) z) (delta L x t) x := by
  have hd := (hl.differentiableOn le_rfl).differentiableAt (Bopen.mem_nhds (inside hx ht))
  have he := (hd.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜:=ℝ) x).const_smul t)).clm_apply
    (hasFDerivAt_id (𝕜:=ℝ) x)
  convert he using 1
  ext v
  simp [delta,add_comm]
  left
  simpa only [real_smul] using hcl _ (inside hx ht) x v

theorem cont_delta (hl : ContDiffOn ℝ 1 L B) :
    ContinuousOn (Function.uncurry (delta L)) (B ×ˢ Icc (0:ℝ) 1) := by
  have hm : MapsTo (fun p : ℂ × ℝ => p.2 • p.1) (B ×ˢ Icc (0:ℝ) 1) B :=
    fun _ hp => inside hp.1 hp.2
  have hc : Continuous (fun p : ℂ × ℝ => p.2 • p.1) := continuous_snd.smul continuous_fst
  have hd := (hl.continuousOn_fderiv_of_isOpen Bopen le_rfl).comp hc.continuousOn hm
  exact (continuousOn_snd.smul (hd.clm_apply continuousOn_fst)).add
    (hl.continuousOn.comp hc.continuousOn hm)

theorem cont_ray (hl : ContDiffOn ℝ 1 L B) {x : ℂ} (hx : x ∈ B) :
    ContinuousOn (fun t : ℝ => L (t • x) x) (Icc (0:ℝ) 1) :=
  (hl.continuousOn.comp (continuous_id.smul continuous_const).continuousOn
    (fun _ ht => inside hx ht)).clm_apply continuousOn_const

theorem delta_bound (hl : ContDiffOn ℝ 1 L B) {x : ℂ} {r : ℝ} (hb : closedBall x r ⊆ B) :
    ∃ C : ℝ, ∀ y ∈ closedBall x r, ∀ t ∈ Icc (0:ℝ) 1, ‖delta L y t‖ ≤ C := by
  have hsub : closedBall x r ×ˢ Icc (0:ℝ) 1 ⊆ B ×ˢ Icc (0:ℝ) 1 :=
    fun _ h => ⟨hb h.1,h.2⟩
  obtain ⟨C,hC⟩ := ((isCompact_closedBall x r).prod
    (isCompact_Icc (a:=(0:ℝ)) (b:=1))).exists_bound_of_continuousOn
      ((cont_delta hl).mono hsub)
  exact ⟨C, fun y hy t ht => hC (y,t) ⟨hy,ht⟩⟩

theorem slice_cont {E : Type*} [TopologicalSpace E] {f : ℂ → ℝ → E} {x : ℂ}
    (hc : ContinuousOn (Function.uncurry f) (B ×ˢ Icc (0:ℝ) 1)) (hx : x ∈ B) :
    ContinuousOn (f x) (Icc (0:ℝ) 1) := by
  have h : Continuous (fun t : ℝ => (x,t)) := continuous_const.prodMk continuous_id
  exact hc.comp h.continuousOn (fun _ ht => ⟨hx,ht⟩)

theorem delta_cont (hl : ContDiffOn ℝ 1 L B) {x : ℂ} (hx : x ∈ B) :
    ContinuousOn (delta L x) (Icc (0:ℝ) 1) :=
  slice_cont (f:=delta L) (cont_delta hl) hx

theorem delta_int (hl : ContDiffOn ℝ 1 L B) {x : ℂ} (hx : x ∈ B) :
    (∫ t in (0:ℝ)..1, delta L x t) = L x := by
  have hct := delta_cont hl hx
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun t : ℝ => t • L (t • x)) (f':=delta L x) (a:=0) (b:=1)
    (fun t ht => ray_diff hl hx (by rw [uIcc_of_le zero_le_one] at ht; exact ht))
    (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le zero_le_one]; exact hct))
  have h0 : (0:ℝ) • L 0 = 0 := by ext v; simp
  simpa only [one_smul,zero_smul,h0,sub_zero] using hf

theorem integrated_deriv {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set H} {x : H} {r C : ℝ}
    (F : H → ℝ → E) (F' : H → ℝ → H →L[ℝ] E) (hr : 0 < r)
    (hx : U ∈ 𝓝 x) (hb : closedBall x r ⊆ U)
    (hc : ∀ y ∈ U, ContinuousOn (F y) (Icc (0:ℝ) 1))
    (ht' : ContinuousOn (F' x) (Icc (0:ℝ) 1))
    (hC : ∀ y ∈ closedBall x r, ∀ t ∈ Icc (0:ℝ) 1, ‖F' y t‖ ≤ C)
    (hd : ∀ y ∈ U, ∀ t ∈ Icc (0:ℝ) 1, HasFDerivAt (fun w => F w t) (F' y t) y) :
    HasFDerivAt (fun y => ∫ t in (0:ℝ)..1, F y t) (∫ t in (0:ℝ)..1, F' x t) x := by
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le'' (F:=F)
    (F':=F') (a:=0) (b:=1) (μ:=volume) (x₀:=x) (bound:=fun _ => C) hr
  · filter_upwards [hx] with y hy
    rw [uIoc_of_le zero_le_one]
    exact ((hc y hy).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · exact ContinuousOn.intervalIntegrable (by rw [uIcc_of_le zero_le_one]; exact hc x (mem_of_mem_nhds hx))
  · rw [uIoc_of_le zero_le_one]
    exact (ht'.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · rw [uIoc_of_le zero_le_one]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact fun y hy => hC y (ball_subset_closedBall hy) t (Ioc_subset_Icc_self ht)
  · exact intervalIntegrable_const
  · rw [uIoc_of_le zero_le_one]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact fun y hy => hd y (hb (ball_subset_closedBall hy)) t (Ioc_subset_Icc_self ht)

set_option maxHeartbeats 400000 in
theorem path_deriv (hl : ContDiffOn ℝ 1 L B) (hcl : Closed L)
    {x : ℂ} (hx : x ∈ B) : HasFDerivAt (path L) (L x) x := by
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (Bopen.mem_nhds hx)
  obtain ⟨C,hC⟩ := delta_bound hl hb
  have hct := delta_cont hl hx
  have he := delta_int hl hx
  have h := integrated_deriv (fun y t => L (t • y) y) (delta L) hr (Bopen.mem_nhds hx)
    hb (fun _ hy => cont_ray hl hy) hct hC (fun _ hy _ ht => space_diff hl hcl hy ht)
  rw [he] at h
  exact h

theorem path_smooth (hl : ContDiffOn ℝ 1 L B) (hcl : Closed L) : ContDiffOn ℝ 2 (path L) B := by
  rw [show (2 : WithTop ℕ∞) = 1+1 by norm_num,contDiffOn_succ_iff_fderiv_of_isOpen Bopen]
  exact ⟨fun _ hz => (path_deriv hl hcl hz).differentiableAt.differentiableWithinAt,
    fun h => by simp at h, hl.congr (fun _ hz => (path_deriv hl hcl hz).fderiv)⟩

end Radial
end
end HotSpots.Physical



namespace HotSpots.Physical
open MeasureTheory Complex Set Metric Transfer Interior Filter
open scoped Topology ComplexConjugate
noncomputable section

open Wirtinger

variable {Ω : Set ℂ} {p : ℂ} {u : ℂ → ℝ} {μ : ℝ}

/-- Only local regularity of a representative of the selected weak solution
is supplied here. The compatibility equation and the primitive are derived. -/
def primitiveOfRepresentative (c : Chart Ω p) (a : Mode Ω u μ)
    (hs : μ * volume.real Ω ≤ 112/33 * Real.pi)
    (A : ℂ → ℂ) (hA : ContDiffOn ℝ 1 A B)
    (he : A =ᵐ[area] solution (c.source u μ) (c.source_good a hs)) : Primitive c a hs := by
  let L := form (D (c.residual u μ)) A
  have hl : ContDiffOn ℝ 1 L B := form_smooth (c.C1_res a) hA
  have hg := representative_strong_B (c.source_good a hs) he hA
    (fun _ hz => (c.source_diff a hz).continuousAt.continuousWithinAt)
  have hcl : Radial.Closed L := fun z hz =>
    form_symm (c.residual_D_diff a z hz)
      ((hA.differentiableOn le_rfl).differentiableAt (Bopen.mem_nhds hz))
      ((c.residual_pde a z hz).trans (hg z hz).symm)
  refine ⟨Radial.path L, fun _ hz =>
    (Radial.path_smooth hl hcl).contDiffAt (Bopen.mem_nhds (of_sq hz)), ?_, ?_, ?_⟩
  · simp [Radial.path]
  · exact fun _ hz => (form_components (Radial.path_deriv hl hcl hz).fderiv).1
  · filter_upwards [memB,he] with z hz h
    exact (form_components (Radial.path_deriv hl hcl hz).fderiv).2.trans h

end
end HotSpots.Physical



namespace HotSpots.Physical
open MeasureTheory Complex Set Metric Transfer Interior Filter
open scoped Topology ComplexConjugate
noncomputable section

open Flux.Plane
open scoped InnerProductSpace ContDiff

namespace Gradient
variable {Ω : Set ℂ} {u : ℂ → ℝ} {f : Scalar (volume.restrict Ω)}
    {G : Field (volume.restrict Ω)} {g : ℂ → ℝ}

theorem scaled (hg : Test Ω 1 g) (a : ℝ) : Test Ω 1 (fun z => g z * a) := by
  exact ⟨hg.1.mul contDiff_const, hg.2.1.mul_right, tsupport_mul_subset_left.trans hg.2.2⟩

theorem applied (hg : Test Ω 1 g) (d : ℂ) (z : ℂ) :
    dir (fun x => g x * d.re) 1 z + dir (fun x => g x * d.im) I z = dir g d z := by
  unfold dir
  have hd : d = d.re • (1:ℂ) + d.im • I := by simp [Complex.real_smul]
  conv => rhs; rw [hd,map_add,map_smul,map_smul]
  rw [fderiv_mul_const (hg.1.differentiable le_rfl z),
      fderiv_mul_const (hg.1.differentiable le_rfl z)]
  simp [mul_comm]

theorem moment (hf : (f,G) ∈ fullGraph Ω (volume.restrict Ω))
    (hv : ∀ᵐ z ∂volume.restrict Ω, f z = u z) (hg : Test Ω 1 g) (d : ℂ) :
    (∫ z in Ω, dir g d z * u z) + (∫ z in Ω, g z * ⟪d,G z⟫_ℝ) = 0 := by
  let ν := volume.restrict Ω
  have hd : Continuous (dir g d) :=
    (hg.1.continuous_fderiv le_rfl).clm_apply continuous_const
  have hs : HasCompactSupport (dir g d) := by
    apply (hg.2.1.fderiv ℝ).of_isClosed_subset (isClosed_tsupport _)
    apply closure_mono
    intro z hz
    change fderiv ℝ g z ≠ 0
    exact fun h => hz (by change fderiv ℝ g z d = 0; rw [h]; rfl)
  have h1 : MemLp (dir g d) 2 ν := hd.memLp_of_hasCompactSupport hs
  have h2 : MemLp (fun z => g z • d) 2 ν := by
    apply (hg.1.continuous.smul continuous_const).memLp_of_hasCompactSupport
    exact hg.2.1.comp_left (g:=fun r : ℝ => r • d) (zero_smul _ _)
  let p : Pair ν := (h1.toLp _,h2.toLp _)
  have hp : p ∈ vectorTests Ω ν := by
    refine ⟨_,_,scaled hg d.re,scaled hg d.im,?_,?_⟩
    · filter_upwards [h1.coeFn_toLp] with z hz
      exact hz.trans (applied hg d z).symm
    · filter_upwards [h2.coeFn_toLp] with z hz
      refine hz.trans ?_
      change g z • d = _
      simp only [real_smul,ofReal_mul]
      linear_combination (g z : ℂ) * (re_add_im d).symm
  have he := hf p hp
  change ⟪p.1,f⟫_ℝ + ⟪p.2,G⟫_ℝ = 0 at he
  rw [L2.inner_def,L2.inner_def] at he
  refine Eq.trans (congrArg₂ (· + ·) ?_ ?_) he
  · apply integral_congr_ae
    filter_upwards [hv,h1.coeFn_toLp] with z hvz hz
    change dir g d z * u z = ⟪h1.toLp _ z,f z⟫_ℝ
    rw [hz,hvz,RCLike.inner_apply]
    simp [mul_comm]
  · apply integral_congr_ae
    filter_upwards [h2.coeFn_toLp] with z hz
    change g z * ⟪d,G z⟫_ℝ = ⟪h2.toLp _ z,G z⟫_ℝ
    rw [hz,real_inner_smul_left]

end Gradient
end
end HotSpots.Physical



namespace HotSpots.Physical
open MeasureTheory Complex Set Metric Transfer Interior Filter
open scoped Topology ComplexConjugate
noncomputable section

open Flux.Plane
open scoped InnerProductSpace ContDiff

namespace Gradient
variable {Ω : Set ℂ} {u : ℂ → ℝ} {f : Scalar (volume.restrict Ω)}
    {G : Field (volume.restrict Ω)}

theorem identify (ho : IsOpen Ω) (ha : volume Ω ≠ ⊤) (hu : ContDiffOn ℝ 1 u Ω)
    (hf : (f,G) ∈ fullGraph Ω (volume.restrict Ω))
    (hv : ∀ᵐ z ∂volume.restrict Ω, f z = u z) (d : ℂ)
    (hip : ∀ g : ℂ → ℝ, Test Ω 1 g →
      (∫ z in Ω, dir g d z * u z) = -(∫ z in Ω, g z * dir u d z)) :
    ∀ᵐ z ∂volume.restrict Ω, ⟪d,G z⟫_ℝ = dir u d z := by
  haveI : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr ha⟩
  let F := fun z => ⟪d,G z⟫_ℝ
  have hF : MemLp F 2 (volume.restrict Ω) := MemLp.const_inner d (Lp.memLp G)
  have hL : LocallyIntegrableOn F Ω volume :=
    IntegrableOn.locallyIntegrableOn (hF.integrable (by norm_num))
  have hc : ContinuousOn (dir u d) Ω :=
    (hu.continuousOn_fderiv_of_isOpen ho le_rfl).clm_apply continuousOn_const
  have hl := hc.locallyIntegrableOn (μ:=volume) ho.measurableSet
  have hz : ∀ᵐ z ∂volume, z ∈ Ω → (F - dir u d) z = 0 := by
    apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hL.sub hl)
    intro g hg hs ht
    have htest : Test Ω 1 g := ⟨hg.of_le (by simp),hs,ht⟩
    have h := moment hf hv htest d
    rw [hip g htest] at h
    have hg2 : MemLp g 2 (volume.restrict Ω) :=
      hg.continuous.memLp_of_hasCompactSupport hs
    have hi : Integrable (fun z => g z * F z) (volume.restrict Ω) := hg2.integrable_mul hF
    have hb : Integrable (fun z => g z * dir u d z) (volume.restrict Ω) := by
      have hx : IntegrableOn (fun z => g z * dir u d z) (tsupport g) volume :=
        (hg.continuous.continuousOn.mul (hc.mono ht)).integrableOn_compact hs
      have h0 : Integrable (fun z => g z * dir u d z) volume := by
        refine (integrableOn_iff_integrable_of_support_subset ?_).mp hx
        exact (subset_tsupport _).trans tsupport_mul_subset_left
      exact h0.integrableOn
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Ω)
      (fun z h => by rw [(not_mem_tsupport_iff_eventuallyEq.mp (fun hz => h (ht hz))).eq_of_nhds];simp)]
    simp only [smul_eq_mul, Pi.sub_apply, mul_sub]
    rw [integral_sub hi hb]
    rw [add_comm,← sub_eq_add_neg] at h
    exact h
  filter_upwards [(ae_restrict_iff' ho.measurableSet).mpr hz] with z h
  exact sub_eq_zero.mp h

theorem norm_eq (ho : IsOpen Ω) (ha : volume Ω ≠ ⊤) (hu : ContDiffOn ℝ 1 u Ω)
    (hf : (f,G) ∈ fullGraph Ω (volume.restrict Ω))
    (hv : ∀ᵐ z ∂volume.restrict Ω, f z = u z)
    (hip : ∀ d : ℂ, ∀ g : ℂ → ℝ, Test Ω 1 g →
      (∫ z in Ω, dir g d z * u z) = -(∫ z in Ω, g z * dir u d z)) :
    ∀ᵐ z ∂volume.restrict Ω, ‖G z‖ = ‖fderiv ℝ u z‖ := by
  filter_upwards [identify ho ha hu hf hv 1 (hip 1),
    identify ho ha hu hf hv I (hip I)] with z h1 h2
  simp [Complex.inner,dir] at h1 h2
  rw [← turn_norm,turn,← h1,← h2, re_add_im, norm_mul, norm_I, one_mul]

end Gradient
end
end HotSpots.Physical



namespace HotSpots.Physical
open MeasureTheory Complex Set Metric Transfer Interior Filter
open scoped Topology ComplexConjugate
noncomputable section

open HotSpots.Flux HotSpots.Flux.Plane
open scoped InnerProductSpace

/-- A variational minimizer with a C² interior representative. -/
structure Attained (Ω : Set ℂ) (u : ℂ → ℝ) (μ : ℝ) where
  op : IsOpen Ω
  fin : volume Ω ≠ ⊤
  connected : IsPreconnected Ω
  smooth : ContDiffOn ℝ 2 u Ω
  f : Scalar (volume.restrict Ω)
  e : Scalar (volume.restrict Ω)
  G : Field (volume.restrict Ω)
  nonzero : f ≠ 0
  one : ∀ᵐ z ∂volume.restrict Ω, e z = 1
  gap : MeanZeroBound (fullGraph Ω (volume.restrict Ω)) e μ
  graph : (f,G) ∈ fullGraph Ω (volume.restrict Ω)
  mean : ⟪f,e⟫_ℝ = 0
  val : ∀ᵐ z ∂volume.restrict Ω, f z = u z
  minimum : μ * ‖f‖^2 = ‖G‖^2

namespace Attained
variable {Ω : Set ℂ} {u : ℂ → ℝ} {μ : ℝ} (a : Attained Ω u μ)

include a

theorem ne : a.e ≠ 0 := by
  intro he
  apply a.nonzero
  apply Lp.ext
  filter_upwards [a.one,Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with z hz h
  rw [he] at hz
  have h1 : (0:ℝ) = 1 := h.symm.trans hz
  exact (zero_ne_one h1).elim

theorem const : (a.e,0) ∈ fullGraph Ω (volume.restrict Ω) := by
  refine smooth_full_graph (Ω:=Ω) (q:=(a.e,0)) (f:=fun _ => (1:ℝ)) contDiff_const a.one ?_
  filter_upwards [Lp.coeFn_zero ℂ 2 (volume.restrict Ω)] with z hz
  exact hz.trans (by simp [dir])

theorem grad : ∀ᵐ z ∂volume.restrict Ω, ‖a.G z‖ = ‖fderiv ℝ u z‖ := by
  have hs : ContDiffOn ℝ 1 u Ω := a.smooth.of_le (by norm_num)
  exact Gradient.norm_eq a.op a.fin hs a.graph a.val
    (fun d _ ht => interior_ibp ht (fun _ hx => hs.contDiffAt (a.op.mem_nhds hx)) d)

theorem pos2 : 0 < ∫ x in Ω, (u x)^2 := by
  have h : (∫ x in Ω, (u x)^2) = ∫ x in Ω, ‖a.f x‖^2 := by
    apply integral_congr_ae
    filter_upwards [a.val] with z hz
    rw [hz,Real.norm_eq_abs,sq_abs]
  rw [h,l2_energy]
  exact sq_pos_of_pos (norm_pos_iff.mpr a.nonzero)

theorem pos : 0 < μ := by
  by_contra! h
  have hz : a.G = 0 := by
    have hle := mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg ‖a.f‖)
    rw [a.minimum] at hle
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg a.G])
  have hs : ContDiffOn ℝ 1 u Ω := a.smooth.of_le (by norm_num)
  have hD : fderiv ℝ u =ᵐ[volume.restrict Ω] 0 := by
    filter_upwards [a.grad,Lp.coeFn_zero ℂ 2 (volume.restrict Ω)] with z he ha
    rw [hz] at he
    exact norm_eq_zero.mp (he.symm.trans ((congrArg norm ha).trans (norm_zero)))
  have h0 : EqOn (fderiv ℝ u) 0 Ω :=
    Measure.eqOn_open_of_ae_eq hD a.op
      (hs.continuousOn_fderiv_of_isOpen a.op le_rfl) continuousOn_const
  obtain ⟨c,hc⟩ := a.op.exists_is_const_of_fderiv_eq_zero a.connected
    (hs.differentiableOn le_rfl) h0
  have hfe : a.f = c • a.e := by
    apply Lp.ext
    filter_upwards [a.val,a.one,ae_restrict_mem a.op.measurableSet,
      Lp.coeFn_smul c a.e] with z hf he ho hsm
    rw [hf,hc z ho,hsm,Pi.smul_apply,he,smul_eq_mul,mul_one]
  have hf2 : ⟪a.f,a.f⟫_ℝ = 0 := by
    calc
      _ = ⟪a.f,c • a.e⟫_ℝ := congrArg (fun v => ⟪a.f,v⟫_ℝ) hfe
      _ = 0 := by rw [real_inner_smul_right,a.mean,mul_zero]
  rw [real_inner_self_eq_norm_sq] at hf2
  exact (sq_pos_of_pos (norm_pos_iff.mpr a.nonzero)).ne' hf2

def bound : Gap Ω μ := ⟨a.e,a.ne,a.const,a.gap⟩

theorem mode : Mode Ω u μ := by
  refine ⟨a.op,a.fin,a.pos,a.smooth,
    helmholtz_from_attainment a.op a.smooth a.val a.ne a.const a.gap a.graph a.mean a.minimum,
    a.pos2,?_⟩
  have hh : μ * (∫ z in Ω, ‖a.f z‖^2) = ∫ z in Ω, ‖a.G z‖^2 := by
    rw [l2_energy, l2_energy, a.minimum]
  have h1 : (∫ x in Ω, (u x)^2) = ∫ z in Ω, ‖a.f z‖^2 := by
    apply integral_congr_ae
    filter_upwards [a.val] with z hz
    rw [hz,Real.norm_eq_abs,sq_abs]
  rw [h1,hh]
  apply integral_congr_ae
  filter_upwards [a.grad] with z hz
  rw [hz]
  rfl

end Attained
end
end HotSpots.Physical




namespace HotSpots.Spectral3
open MeasureTheory Set Filter Metric Complex HotSpots.Flux HotSpots.Flux.Plane
open scoped InnerProductSpace Topology ContDiff
noncomputable section

/-- Antiderivative of H in the squared radial coordinate. -/
def primitiveH (s : ℝ) := if s ≤ 1 then s-s^2/6 else 4/3*Real.sqrt s-1/2

theorem primitiveH_deriv (s : ℝ) : HasDerivAt primitiveH (H s) s := by
  have hi : ∀ x ≤ (1:ℝ), primitiveH x = x-x^2/6 := fun x h => if_pos h
  have ho : ∀ x ≥ (1:ℝ), primitiveH x = 4/3*Real.sqrt x-1/2 := by
    intro x h
    rcases eq_or_lt_of_le h with rfl|hx
    · norm_num [primitiveH]
    exact if_neg (not_le.mpr hx)
  have h1 (t : ℝ) (ht : t ≤ 1) :
      HasDerivAt (fun u : ℝ => u-u^2/6) (H t) t := by
    convert (hasDerivAt_id' t).sub (((hasDerivAt_id' t).pow 2).div_const 6) using 1
    rw [H,if_pos ht]
    ring
  have h2 (t : ℝ) (ht : 1 ≤ t) :
      HasDerivAt (fun u : ℝ => 4/3*Real.sqrt u-1/2) (H t) t := by
    have h : 0 < t := by linarith
    convert ((Real.hasDerivAt_sqrt h.ne').const_mul (4/3)).sub_const (1/2) using 1
    rcases eq_or_lt_of_le ht with rfl|hx
    · norm_num [H]
    rw [H,if_neg (not_le.mpr hx)]
    ring
  rcases lt_trichotomy s 1 with h|rfl|h
  · exact (h1 s h.le).congr_of_eventuallyEq ((gt_mem_nhds h : ∀ᶠ u in 𝓝 s, u < 1).mono
      fun u hu => hi u hu.le)
  · rw [← hasDerivWithinAt_univ,← Iic_union_Ici (a := (1:ℝ))]
    exact ((h1 1 le_rfl).hasDerivWithinAt.congr hi (hi 1 le_rfl)).union
      ((h2 1 le_rfl).hasDerivWithinAt.congr ho (ho 1 le_rfl))
  · exact (h2 s h.le).congr_of_eventuallyEq ((lt_mem_nhds h : ∀ᶠ u in 𝓝 s, 1 < u).mono
      fun u hu => ho u hu.le)

/-- Subtract the value centered at zero before integrating. The two terms
separately could have divergent integrals on an unbounded domain. -/
def increment (R : ℝ) (a z : ℂ) : ℝ :=
  R/2 * primitiveH (rho a R z) - R/2 * primitiveH (rho 0 R z)

def incrementD (R : ℝ) (a z : ℂ) : ℂ →L[ℝ] ℝ :=
  -(trial reCLM a R z) • reCLM - (trial imCLM a R z) • imCLM

theorem increment_deriv {R : ℝ} (hR : 0 < R) (a z : ℂ) :
    HasFDerivAt (fun b => increment R b z) (incrementD R a z) a := by
  have h (M : ℂ →L[ℝ] ℝ) : HasFDerivAt (fun b => coord M b R z) (R⁻¹ • (-M)) a :=
    (M.hasFDerivAt.const_sub (M z)).mul_const _
  have hd := ((h reCLM).mul (h reCLM)).add ((h imCLM).mul (h imCLM))
  simp only [← sq] at hd
  have hG := (((primitiveH_deriv _).comp_hasFDerivAt a hd).const_mul (R/2)).sub_const
    (R/2 * primitiveH (rho 0 R z))
  convert hG using 1
  ext v
  simp only [incrementD,trial,rho,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.neg_apply,smul_eq_mul]
  field_simp
  ring

private theorem g_sq_le_one {t : ℝ} (ht : 0 ≤ t) : (g t)^2 ≤ 1 := by
  by_cases h : t ≤ 1
  · rw [g,if_pos h]
    have h1 : t^2 ≤ 1 := by nlinarith
    have h2 : 0 ≤ t-t^3/3 := by nlinarith [mul_le_mul_of_nonneg_left h1 ht]
    have h3 : t-t^3/3 ≤ 1 := by nlinarith [pow_nonneg ht 3]
    nlinarith
  · rw [g,if_neg h]
    norm_num

theorem incrementD_bound {R : ℝ} (hR : 0 < R) (a z : ℂ) : ‖incrementD R a z‖ ≤ 2 := by
  have h := (value_sum a hR z).trans_le (g_sq_le_one (by positivity))
  have hx : ‖trial reCLM a R z‖ ≤ 1 :=
    by nlinarith [sq_nonneg ‖trial imCLM a R z‖]
  have hy : ‖trial imCLM a R z‖ ≤ 1 :=
    by nlinarith [sq_nonneg ‖trial reCLM a R z‖]
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  simp only [incrementD,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    smul_eq_mul,reCLM_apply,imCLM_apply]
  apply le_trans (norm_sub_le _ _)
  rw [norm_mul,norm_mul,norm_neg,two_mul]
  exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hx).trans
    (by rw [Real.norm_eq_abs]; exact abs_re_le_norm _))
    ((mul_le_of_le_one_left (norm_nonneg _) hy).trans
    (by rw [Real.norm_eq_abs]; exact abs_im_le_norm _))

theorem increment_bound {R : ℝ} (hR : 0 < R) (a z : ℂ) : ‖increment R a z‖ ≤ 2 * ‖a‖ := by
  have h := (convex_univ : Convex ℝ (univ : Set ℂ)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun b _ => (increment_deriv hR b z).hasFDerivWithinAt) (fun b _ => incrementD_bound hR b z)
    (mem_univ 0) (mem_univ a)
  simpa [increment] using h

private theorem increment_cont (R : ℝ) (a : ℂ) : Continuous (increment R a) := by
  have h : Continuous primitiveH :=
    continuous_iff_continuousAt.mpr fun s => (primitiveH_deriv s).continuousAt
  have hρ (b : ℂ) : Continuous (rho b R) := by
    unfold rho coord
    fun_prop
  exact (continuous_const.mul (h.comp (hρ a))).sub (continuous_const.mul (h.comp (hρ 0)))

private theorem incrementD_cont (R : ℝ) (a : ℂ) : Continuous (incrementD R a) :=
  ((trial_smooth reCLM a R).continuous.neg.smul continuous_const).sub
    ((trial_smooth imCLM a R).continuous.smul continuous_const)

variable {ν : Measure ℂ} [IsFiniteMeasure ν]

private theorem increment_int {R : ℝ} (hR : 0 < R) (a : ℂ) :
    Integrable (increment R a) ν :=
  (integrable_const (2*‖a‖)).mono' (increment_cont R a).aestronglyMeasurable
    (Eventually.of_forall fun z => increment_bound hR a z)

private theorem incrementD_int {R : ℝ} (hR : 0 < R) (a : ℂ) :
    Integrable (incrementD R a) ν :=
  (integrable_const 2).mono' (incrementD_cont R a).aestronglyMeasurable
    (Eventually.of_forall fun z => incrementD_bound hR a z)

def objective (ν : Measure ℂ) (R : ℝ) (a : ℂ) := ∫ z, increment R a z ∂ν

theorem objective_deriv {R : ℝ} (hR : 0 < R) (a : ℂ) :
    HasFDerivAt (objective ν R) (∫ z, incrementD R a z ∂ν) a := by
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := increment R) (F' := incrementD R) (bound := fun _ => 2)
    zero_lt_one (Eventually.of_forall fun b => (increment_cont R b).aestronglyMeasurable)
    (increment_int hR a) (incrementD_cont R a).aestronglyMeasurable
    (Eventually.of_forall fun z b _ => incrementD_bound hR b z) (integrable_const _)
    (Eventually.of_forall fun z b _ => increment_deriv hR b z)

/-- The radial distance ratio tends to one at infinity, with the source
point held fixed. -/
private theorem distance_ratio (z : ℂ) :
    Tendsto (fun a : ℂ => ‖z-a‖/‖a‖) (cocompact ℂ) (𝓝 1) := by
  have hn : Tendsto (fun a : ℂ => ‖a‖) (cocompact ℂ) atTop :=
    tendsto_norm_cocompact_atTop
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (hn.const_div_atTop ‖z‖)
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with a ha
  rw [Real.norm_eq_abs,div_sub_one ha.ne',abs_div,abs_of_pos ha]
  apply div_le_div_of_nonneg_right _ ha.le
  rw [abs_le]
  have h := norm_sub_norm_le a z
  rw [norm_sub_rev] at h
  constructor <;> linarith [norm_sub_le z a]

theorem increment_limit {R : ℝ} (hR : 0 < R) (z : ℂ) :
    Tendsto (fun a : ℂ => increment R a z / ‖a‖) (cocompact ℂ) (𝓝 (2/3)) := by
  let C := R/4 + R/2 * primitiveH (rho 0 R z)
  have hn : Tendsto (fun a : ℂ => ‖a‖) (cocompact ℂ) atTop :=
    tendsto_norm_cocompact_atTop
  have h := ((distance_ratio z).const_mul (2/3)).sub (hn.const_div_atTop C)
  rw [mul_one,sub_zero] at h
  apply h.congr'
  filter_upwards [hn.eventually (eventually_gt_atTop (R+‖z‖))] with a ha
  have hr : 1 < ‖z-a‖/R := by
    rw [one_lt_div hR]
    have he := norm_sub_norm_le a z
    rw [norm_sub_rev] at he
    linarith
  have hq : 1 < (‖z-a‖/R)^2 := by nlinarith
  unfold increment
  rw [rho_eq a, primitiveH, if_neg (not_le.mpr hq),Real.sqrt_sq (by linarith)]
  unfold C
  have ha' : 0 < ‖a‖ := by linarith [norm_nonneg z]
  field_simp
  ring

theorem objective_ratio {R : ℝ} (hR : 0 < R) :
    Tendsto (fun a : ℂ => objective ν R a / ‖a‖)
      (cocompact ℂ) (𝓝 (ν.real univ * (2/3))) := by
  have hn : Tendsto (fun a : ℂ => ‖a‖) (cocompact ℂ) atTop :=
    tendsto_norm_cocompact_atTop
  haveI : (cocompact ℂ).IsCountablyGenerated := by
    rw [← Metric.cobounded_eq_cocompact,← comap_norm_atTop]
    infer_instance
  have h : Tendsto (fun a : ℂ => ∫ z, increment R a z / ‖a‖ ∂ν)
      (cocompact ℂ) (𝓝 (∫ _z : ℂ, (2/3:ℝ) ∂ν)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => 2)
      (Eventually.of_forall fun a => ((increment_int hR a).div_const ‖a‖).1) _
      (integrable_const _) (Eventually.of_forall fun z => increment_limit hR z)
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with a ha
    refine Eventually.of_forall fun z => ?_
    rw [norm_div,Real.norm_eq_abs ‖a‖,abs_of_pos ha,div_le_iff₀ ha]
    exact increment_bound hR a z
  simpa only [integral_div,integral_const,smul_eq_mul,objective,mul_div_assoc] using h

theorem objective_proper {R : ℝ} (hR : 0 < R) (hp : 0 < ν.real univ) :
    Tendsto (objective ν R) (cocompact ℂ) atTop := by
  have hn : Tendsto (fun a : ℂ => ‖a‖) (cocompact ℂ) atTop :=
    tendsto_norm_cocompact_atTop
  have h := hn.atTop_mul_pos (show 0 < ν.real univ * (2/3) by positivity) (objective_ratio hR)
  apply h.congr'
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with a ha
  exact mul_div_cancel₀ _ ha.ne'

/-- A proper differentiable objective attains its minimum. Evaluation
of its first variation at 1 and i gives the two centering equations. -/
theorem common_center {R : ℝ} (hR : 0 < R) (hp : 0 < ν.real univ) :
    ∃ a : ℂ, (∫ z, trial reCLM a R z ∂ν) = 0 ∧ (∫ z, trial imCLM a R z ∂ν) = 0 := by
  have hc : Continuous (objective ν R) := continuous_iff_continuousAt.mpr fun a =>
    (objective_deriv hR a).continuousAt
  obtain ⟨a,ha⟩ := hc.exists_forall_le (objective_proper hR hp)
  have hmin : IsLocalMin (objective ν R) a := Eventually.of_forall ha
  have h := hmin.hasFDerivAt_eq_zero (objective_deriv hR a)
  have hv (v : ℂ) : (∫ z, incrementD R a z v ∂ν) = 0 := by
    rw [← ContinuousLinearMap.integral_apply (incrementD_int hR a),h]
    rfl
  exact ⟨a, by simpa [incrementD,integral_neg] using hv 1, by simpa [incrementD,integral_neg] using hv I⟩

theorem spectral_bound {Ω : Set ℂ} {e : Scalar (volume.restrict Ω)} {μ : ℝ}
    (hm : MeasurableSet Ω) (hf : volume Ω ≠ ⊤) (hv : 0 < volume Ω)
    (hμ : 0 ≤ μ) (gap : MeanZeroBound (fullGraph Ω (volume.restrict Ω)) e μ)
    (he : ∀ᵐ z ∂volume.restrict Ω, e z = 1) :
    μ * volume.real Ω ≤ 112/33 * Real.pi := by
  have h : 0 < volume.real Ω := ENNReal.toReal_pos hv.ne' hf
  haveI : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hf⟩
  let R := Real.sqrt (volume.real Ω / Real.pi)
  have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hr : volume.real Ω = R^2 * Real.pi := by
    rw [Real.sq_sqrt (by positivity : 0 ≤ volume.real Ω / Real.pi),
      div_mul_cancel₀ _ Real.pi_pos.ne']
  have hp : 0 < (volume.restrict Ω).real univ := by
    rw [measureReal_restrict_apply_univ]
    exact h
  obtain ⟨_,hx,hy⟩ := common_center hR hp
  exact area_of_center hm hf hμ gap he hR hr hx hy

/-- The single linear constraint may be represented by any e. If the
gap is positive, constants do not lie in its kernel. For a trial
orthogonal to constants, movement parallel to a constant does not
decrease the L² norm and leaves the gradient unchanged. -/
theorem change_constraint {S Y : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {V : Submodule ℝ (S × Y)}
    {e u : S} {μ : ℝ} (hμ : 0 < μ) (gap : MeanZeroBound V e μ)
    (hu : u ≠ 0) (hc : (u,0) ∈ V) : MeanZeroBound V u μ := by
  have hn : ⟪u,e⟫_ℝ ≠ 0 := by
    intro h
    have h0 : μ * ‖u‖^2 ≤ ‖(0 : Y)‖^2 := gap (u,0) hc h
    simp only [norm_zero,zero_pow (by decide : 2 ≠ 0)] at h0
    exact (not_le.mpr (mul_pos hμ (sq_pos_of_pos (norm_pos_iff.mpr hu)))) h0
  intro q hq hv
  let t := ⟪q.1,e⟫_ℝ / ⟪u,e⟫_ℝ
  have ht : (q.1 - t • u,q.2) ∈ V := by
    have h := V.sub_mem hq (V.smul_mem t hc)
    change (q.1 - t • u,q.2 - t • (0 : Y)) ∈ V at h
    simpa using h
  have hh : ⟪q.1 - t • u,e⟫_ℝ = 0 := by
    unfold t
    rw [inner_sub_left,real_inner_smul_left,div_mul_cancel₀ _ hn,sub_self]
  refine le_trans ?_ (gap (q.1 - t • u,q.2) ht hh)
  change μ * ‖q.1‖^2 ≤ μ * ‖q.1 - t • u‖^2
  rw [norm_sub_sq_real,real_inner_smul_right,hv,mul_zero,mul_zero,sub_zero]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hμ.le

/-- The planar estimate needs neither regularity of the boundary nor
boundedness of Ω. The full-graph inequality is the sole spectral input. -/
theorem area_of_gap {Ω : Set ℂ} {e : Scalar (volume.restrict Ω)} {μ : ℝ}
    (hm : MeasurableSet Ω) (hf : volume Ω ≠ ⊤) (hμ : 0 < μ)
    (gap : MeanZeroBound (fullGraph Ω (volume.restrict Ω)) e μ) :
    μ * volume.real Ω ≤ 112/33 * Real.pi := by
  by_cases hz : volume Ω = 0
  · rw [measureReal_def,hz,ENNReal.toReal_zero,mul_zero]
    positivity
  let ν := volume.restrict Ω
  haveI : IsFiniteMeasure ν :=
    ⟨by unfold ν; rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hf⟩
  have hi : MemLp (fun _ : ℂ => (1:ℝ)) 2 ν :=
    MemLp.of_bound continuous_const.aestronglyMeasurable 1 (Eventually.of_forall fun _ => by simp)
  let u : Scalar ν := hi.toLp _
  have hu : ∀ᵐ z ∂ν, u z = 1 := hi.coeFn_toLp
  have hc : (u,0) ∈ fullGraph Ω ν := by
    refine smooth_full_graph (Ω := Ω) (q := (u,0)) (f := fun _ => (1:ℝ)) contDiff_const hu ?_
    change ∀ᵐ z ∂ν, (0 : HotSpots.Flux.Plane.Field ν) z = _
    filter_upwards [Lp.coeFn_zero ℂ 2 ν] with z h
    exact h.trans (by simp [dir])
  have hu0 : u ≠ 0 := by
    intro h
    have he : (fun _ : ℂ => (1:ℝ)) =ᵐ[ν] (fun _ => 0) := by
      filter_upwards [hu,Lp.coeFn_zero ℝ 2 ν] with z h1 h0
      rw [h] at h1
      exact h1.symm.trans h0
    have hm0 := integral_congr_ae he
    rw [integral_const,integral_zero,smul_eq_mul,mul_one] at hm0
    unfold ν at hm0
    rw [measureReal_restrict_apply_univ] at hm0
    exact (ENNReal.toReal_pos hz hf).ne' hm0
  exact spectral_bound hm hf (pos_iff_ne_zero.mpr hz) hμ.le
    (change_constraint hμ gap hu0 hc) hu

end
end HotSpots.Spectral3


namespace HotSpots.Physical
open MeasureTheory Complex Set Metric Transfer Interior Filter
open scoped Topology ComplexConjugate
noncomputable section

open Flux Flux.Plane
open scoped InnerProductSpace

/-- The Rayleigh quotient on the distributional gradient graph. -/
def quotient {Ω : Set ℂ} (v : Scalar (volume.restrict Ω))
    (G : Field (volume.restrict Ω)) : ℝ := ‖G‖^2 / ‖v‖^2

/-- Minimization over nonzero mean-zero functions. The additional C²
representative is specified outside this variational definition. -/
structure Minimizer (Ω : Set ℂ) where
  f : Scalar (volume.restrict Ω)
  G : Field (volume.restrict Ω)
  graph : (f,G) ∈ fullGraph Ω (volume.restrict Ω)
  nonzero : f ≠ 0
  mean : (∫ z in Ω, f z) = 0
  minimal : ∀ q ∈ fullGraph Ω (volume.restrict Ω), q.1 ≠ 0 →
    (∫ z in Ω, q.1 z) = 0 → quotient f G ≤ quotient q.1 q.2

namespace Minimizer
variable {Ω : Set ℂ} (b : Minimizer Ω)

def value := quotient b.f b.G

def attain (ho : IsOpen Ω) (ha : volume Ω ≠ ⊤) [SimplyConnectedSpace Ω]
    {u : ℂ → ℝ} (hu : ContDiffOn ℝ 2 u Ω) (hv : ∀ᵐ z ∂volume.restrict Ω, b.f z = u z) :
    Attained Ω u b.value := by
  haveI : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr ha⟩
  have hi : MemLp (fun _ : ℂ => (1:ℝ)) 2 (volume.restrict Ω) :=
    MemLp.of_bound continuous_const.aestronglyMeasurable 1 (Eventually.of_forall fun _ => by simp)
  let e := hi.toLp _
  have he : ∀ᵐ z ∂volume.restrict Ω, e z = (1:ℝ) := hi.coeFn_toLp
  have hm (f : Scalar (volume.restrict Ω)) : ⟪f,e⟫_ℝ = ∫ z in Ω, f z := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [he] with z hz
    rw [real_scalar_inner,hz,mul_one]
  refine ⟨ho,ha,isPreconnected_iff_preconnectedSpace.mpr inferInstance,hu,
    b.f,e,b.G,b.nonzero,he,?_,b.graph,(hm b.f).trans b.mean,hv,?_⟩
  · intro q hq hmean
    by_cases hn : q.1 = 0
    · simp [hn,sq_nonneg]
    exact (le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hn))).mp
      (b.minimal q hq hn ((hm q.1).symm.trans hmean))
  · exact div_mul_cancel₀ _ (sq_pos_of_pos (norm_pos_iff.mpr b.nonzero)).ne'

end Minimizer
end
end HotSpots.Physical



namespace HotSpots.Physical
open MeasureTheory Complex Set Metric Transfer Interior Filter
open scoped Topology ComplexConjugate
noncomputable section

open Flux Flux.Plane Wave3
namespace Chart
variable {Ω : Set ℂ} {p : ℂ} (c : Chart Ω p)

theorem ae_pull (ho : IsOpen Ω) {P : ℂ → Prop}
    (h : ∀ᵐ x ∂volume.restrict Ω, P x) : ∀ᵐ z ∂area, P (c.φ z) := by
  rw [ae_iff,Measure.restrict_apply' ho.measurableSet] at h
  rw [area_eq,ae_iff,Measure.restrict_apply' Bopen.measurableSet]
  have h0 := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    ((c.holo.restrictScalars ℝ).mono (inter_subset_right (s:={x | ¬P x}))) h
  refine measure_mono_null ?_ h0
  intro z hz
  exact ⟨c.φ z,⟨hz.1,c.onto.mapsTo hz.2⟩,c.inverse.1 hz.2⟩

theorem d_ne (ho : IsOpen Ω) {z : ℂ} (hz : z ∈ B) : deriv c.φ z ≠ 0 := by
  have hid : c.h ∘ c.φ =ᶠ[𝓝 z] id := by
    filter_upwards [Bopen.mem_nhds hz] with y hy
    exact c.inverse.1 hy
  have h := hid.deriv_eq
  rw [deriv_comp z (c.holo.differentiableAt (ho.mem_nhds (c.onto.mapsTo hz)))
    (c.hol_at hz),deriv_id] at h
  exact fun he => by rw [he,mul_zero] at h; exact zero_ne_one h

/-- Inverse transport for a multiplier whose squared modulus is proportional
to the Jacobian. This constructs the field and proves its L² membership. -/
theorem transfer_L2 (ho : IsOpen Ω) {F w : ℂ → ℂ}
    (hF : MemLp F 2 area) (hw : AEStronglyMeasurable w area)
    {k : ℝ} (hk : 0 < k) (hs : ∀ z ∈ B, ‖w z‖^2 = k * ‖deriv c.φ z‖^2) :
    ∃ y : Field (volume.restrict Ω), ∀ᵐ z ∂area, F z = w z * y (c.φ z) := by
  let v := (hF.1.mk F / hw.mk w) ∘ c.h
  have hv : AEStronglyMeasurable v (volume.restrict Ω) :=
    ((hF.1.measurable_mk.div hw.measurable_mk).comp_aemeasurable
      (c.holo.continuousOn.aemeasurable ho.measurableSet)).aestronglyMeasurable
  have he : ∀ᵐ z ∂area, F z = w z * v (c.φ z) := by
    filter_upwards [memB,hF.1.ae_eq_mk, hw.ae_eq_mk] with z hz hf h
    have hn : w z ≠ 0 := by
      have hp := mul_pos hk (sq_pos_of_pos (norm_pos_iff.mpr (c.d_ne ho hz)))
      rw [← hs z hz] at hp
      exact fun h0 => by simp [h0] at hp
    simp only [v,Function.comp_apply,c.inverse.1 hz,Pi.div_apply,← hf,← h]
    field_simp
  have hL : MemLp v 2 (volume.restrict Ω) := by
    apply (memLp_two_iff_integrable_sq_norm hv).mpr
    have hc := change_int Bopen c.hol c.onto.injOn (fun x => ‖v x‖^2)
    rw [c.image] at hc
    unfold IntegrableOn at hc
    rw [← area_eq] at hc
    apply hc.mpr
    refine (((memLp_two_iff_integrable_sq_norm hF.1).mp hF).div_const k).congr ?_
    filter_upwards [memB,he] with z hz heq
    simp only [heq,norm_mul,mul_pow,hs z hz]
    field_simp
    ring
  refine ⟨hL.toLp _, ?_⟩
  filter_upwards [he,c.ae_pull ho hL.coeFn_toLp] with z h1 h2
  rw [h2,h1]

end Chart
end
end HotSpots.Physical



namespace HotSpots.Physical
open MeasureTheory Complex Set Metric Transfer Interior Filter
open scoped Topology ComplexConjugate
noncomputable section

open Flux Flux.Plane Wave3

/-- Inverse transport of the mass and the differential expression.
The only conditions left for these fields are the weak test equations. -/
structure Transported {Ω : Set ℂ} {p : ℂ} (c : Chart Ω p) (μ : ℝ) (Y Z : ℂ → Vec) where
  y : Fin 2 → Field (volume.restrict Ω)
  v : Fin 2 → Scalar (volume.restrict Ω)
  w : Fin 2 → Scalar (volume.restrict Ω)
  val : ∀ i, ∀ᵐ z ∂area, Y z i = weight (c.m μ) z * y i (c.φ z)
  der : ∀ i, ∀ᵐ z ∂area, 2 * Z z i =
    deriv c.φ z * ((v i (c.φ z) : ℂ) + (w i (c.φ z) : ℂ) * I)

namespace Transported
variable {Ω : Set ℂ} {p : ℂ} {μ : ℝ} {c : Chart Ω p} {Y Z : ℂ → Vec}

def Tests (b : Transported c μ Y Z) : Prop :=
  (∀ i, WeakDiv (zeroGraph Ω (volume.restrict Ω)) (b.y i) (b.v i)) ∧
  (∀ i, WeakCurl (fullGraph Ω (volume.restrict Ω)) (rotate (volume.restrict Ω))
    (b.y i) (b.w i))

def traces (b : Transported c μ Y Z) (ht : b.Tests) : Traces c μ Y Z :=
  ⟨b.y,b.v,b.w,ht.1,ht.2,b.val,b.der⟩

theorem component {V : ℂ → Vec} (h : MemLp V 2 area) (i : Fin 2) :
    MemLp (fun z => V z i) 2 area := by
  refine ((EuclideanSpace.proj i : Vec →L[ℂ] ℂ).comp_memLp (h.toLp _)).ae_eq ?_
  filter_upwards [h.coeFn_toLp] with z hz
  change (h.toLp _ z) i = V z i
  rw [hz]

def ofDisk (ho : IsOpen Ω) (hp : 0 < μ) (hm : Integrable (c.m μ) area)
    (hY : MemLp Y 2 area) (hZ : MemLp Z 2 area) : Transported c μ Y Z := by
  have hy (i : Fin 2) := c.transfer_L2 ho (component hY i) (weight_meas hm)
    (show 0 < μ/4 by positivity) (fun z _ => weight_nsq (c.m_nonneg hp z))
  have ht (i : Fin 2) := c.transfer_L2 ho ((component hZ i).const_mul 2)
    (aestronglyMeasurable_deriv c.φ area) one_pos (fun _ _ => (one_mul _).symm)
  let t := fun i => (ht i).choose
  have hr (i : Fin 2) : MemLp (fun x => (t i x).re) 2 (volume.restrict Ω) :=
    (Lp.memLp (t i)).re
  have hi (i : Fin 2) : MemLp (fun x => (t i x).im) 2 (volume.restrict Ω) :=
    (Lp.memLp (t i)).im
  refine ⟨fun i => (hy i).choose, fun i => (hr i).toLp _, fun i => (hi i).toLp _,
    fun i => (hy i).choose_spec, ?_⟩
  intro i
  filter_upwards [(ht i).choose_spec, c.ae_pull ho (hr i).coeFn_toLp,
    c.ae_pull ho (hi i).coeFn_toLp] with z he h1 h2
  rw [h1,h2,Complex.re_add_im]
  exact he

end Transported
end
end HotSpots.Physical



namespace HotSpots.Physical
open MeasureTheory Complex Set Metric Transfer Interior Filter
open scoped Topology ComplexConjugate
noncomputable section

open Wave3 Wirtinger
namespace Primitive
variable {Ω : Set ℂ} {p : ℂ} {u : ℂ → ℝ} {μ : ℝ}
    {c : Chart Ω p} {a : Mode Ω u μ} {hs : μ * volume.real Ω ≤ 112/33 * Real.pi}
    (r : Primitive c a hs)

theorem mass_L2 : MemLp r.Y 2 area := by
  have hx := x_mem (c.int_m a) r.wave_input.measurableP r.measQ (c.ae_nn a.pos) r.imass r.igain
  have hv := v_mem c.hol μ p (c.int_m a) (c.ae_nn a.pos)
  have he : Rep (hx.toLp _ + turn u p • Γ (hv.toLp _)) r.Y :=
    (repLift hx).add ((repLift hv).gamma.smul (turn u p))
  exact (Lp.memLp _).ae_eq he

theorem derivative_L2 : MemLp r.Z 2 area := by
  have hx := cutoff_x (Derivative3.build r.deriv_data) r.wave_input.measurableP
    r.wave_input.measurableT
  have hv := dv_mem a.pos c.hol p (m:=c.m μ) (fun _ _ => rfl) (c.int_m a)
  have hk := extra_mem c.hol μ p
  have he : Rep (hx.toLp _ + turn u p • (Γ (hv.toLp _) + hk.toLp _)) r.Z :=
    (repLift hx).add (((repLift hv).gamma.add (repLift hk)).smul (turn u p))
  exact (Lp.memLp _).ae_eq he

def transported : Transported c μ r.Y r.Z :=
  Transported.ofDisk a.op a.pos (c.int_m a) r.mass_L2 r.derivative_L2

end Primitive
end
end HotSpots.Physical



namespace HotSpots.Physical
open MeasureTheory Complex Set Metric Transfer Interior Filter
open scoped Topology ComplexConjugate
noncomputable section


namespace Attained
variable {Ω : Set ℂ} {p : ℂ} {u : ℂ → ℝ} {μ : ℝ} (a : Attained Ω u μ)
include a in
theorem area_cap : μ * volume.real Ω ≤ 112/33 * Real.pi :=
  Spectral3.area_of_gap a.op.measurableSet a.fin a.pos a.gap

/-- The disk solution is selected by Riesz representation. The extra
regularity input asks for a C¹ version of that fixed solution. -/
def regular (c : Chart Ω p) (A : ℂ → ℂ) : Prop :=
  ContDiffOn ℝ 1 A B ∧ A =ᵐ[area] solution (c.source u μ) (c.source_good a.mode a.area_cap)

def primitive (c : Chart Ω p) (A : ℂ → ℂ) (hA : a.regular c A) :
    Primitive c a.mode a.area_cap :=
  primitiveOfRepresentative c a.mode a.area_cap A hA.1 hA.2

/-- The record is built here. Weak tests for the two specific fields
are the remaining transport hypothesis. -/
def comparison (c : Chart Ω p) (hpot : Potential Ω) (A : ℂ → ℂ) (hA : a.regular c A)
    (w : (a.primitive c A hA).transported.Tests) :
    Transfer.ComparisonData Ω u μ p :=
  (a.primitive c A hA).comparisonData a.bound hpot ((a.primitive c A hA).transported.traces w)

theorem gradient (c : Chart Ω p) (hpot : Potential Ω) (A : ℂ → ℂ) (hA : a.regular c A)
    (w : (a.primitive c A hA).transported.Tests) :
    (∫ x in Ω, weighted u c.h x) / (1000 * Real.sqrt (∫ x in Ω, (u x)^2)) ≤
      ‖fderiv ℝ u p‖ :=
  Transfer.estimate a.op (a.smooth.of_le (by norm_num)) a.pos a.pos2 a.mode.en
    (a.comparison c hpot A hA w)

/-- One interior chart is sufficient. The statement retains explicit
premises for the Sobolev potential, regular representative and weak tests. -/
theorem hot_spots (c : Chart Ω p) (hpot : Potential Ω) (A : ℂ → ℂ → ℂ)
    (hA : ∀ x, ∀ hx : x ∈ Ω, a.regular (c.recenter x hx) (A x))
    (ht : ∀ x, ∀ hx : x ∈ Ω, (a.primitive (c.recenter x hx) (A x) (hA x hx)).transported.Tests) :
    (∀ x ∈ Ω, fderiv ℝ u x ≠ 0 ∧ ¬ IsLocalExtr u x) ∧
    (∀ ε > 0, (⨆ x ∈ layer Ω ε, (u x : EReal)) = (⨆ x ∈ Ω, (u x : EReal)) ∧
      (⨅ x ∈ layer Ω ε, (u x : EReal)) = (⨅ x ∈ Ω, (u x : EReal))) := by
  apply Transfer.boundary_layers a.op a.fin (a.smooth.of_le (by norm_num))
    a.pos a.pos2 a.mode.en
  intro x hx
  exact ⟨a.comparison (c.recenter x hx) hpot (A x) (hA x hx) (ht x hx)⟩

end Attained

namespace Minimizer
variable {Ω : Set ℂ} {u : ℂ → ℝ} {p : ℂ} [SimplyConnectedSpace Ω]

/-- The quantitative comparison at a point, with the actual variational
quotient. The chart, potential, regularity and test conditions are explicit. -/
def comparisonOfMinimum (b : Minimizer Ω) (ho : IsOpen Ω) (ha : volume Ω ≠ ⊤)
    (hu : ContDiffOn ℝ 2 u Ω) (hv : ∀ᵐ z ∂volume.restrict Ω, b.f z = u z)
    (c : Chart Ω p) (hpot : Potential Ω) (A : ℂ → ℂ)
    (hr : (b.attain ho ha hu hv).regular c A)
    (ht : ((b.attain ho ha hu hv).primitive c A hr).transported.Tests) :
    Transfer.ComparisonData Ω u b.value p :=
  (b.attain ho ha hu hv).comparison c hpot A hr ht

theorem hot_spots (b : Minimizer Ω) (ho : IsOpen Ω) (ha : volume Ω ≠ ⊤)
    (hu : ContDiffOn ℝ 2 u Ω) (hv : ∀ᵐ z ∂volume.restrict Ω, b.f z = u z)
    (c : Chart Ω p) (hpot : Potential Ω) (A : ℂ → ℂ → ℂ)
    (hr : ∀ x, ∀ hx : x ∈ Ω, (b.attain ho ha hu hv).regular (c.recenter x hx) (A x))
    (ht : ∀ x, ∀ hx : x ∈ Ω, ((b.attain ho ha hu hv).primitive
      (c.recenter x hx) (A x) (hr x hx)).transported.Tests) :
    (∀ x ∈ Ω, fderiv ℝ u x ≠ 0 ∧ ¬ IsLocalExtr u x) ∧
    (∀ ε > 0, (⨆ x ∈ layer Ω ε, (u x : EReal)) = (⨆ x ∈ Ω, (u x : EReal)) ∧
      (⨅ x ∈ layer Ω ε, (u x : EReal)) = (⨅ x ∈ Ω, (u x : EReal))) :=
  (b.attain ho ha hu hv).hot_spots c hpot A hr ht

end Minimizer

end
end HotSpots.Physical

