# planar-hot-spots
Planar Hot Spots Without Boundary Regularity: quantitative gradient estimates, conformal analysis, Neumann spectral theory, and Lean 4 formalization.

# Planar Hot Spots Without Boundary Regularity

A mathematical investigation of Rauch’s Hot Spots Conjecture and Bañuelos’s general-domain question.

## Abstract

This work develops a quantitative framework for the absence of interior critical points of first nonconstant Neumann eigenfunctions on simply connected, finite-area planar domains.

The approach combines conformal geometry, weighted elliptic equations, Sobolev potentials, variational inequalities, and comparison-field constructions. It addresses irregular boundaries and repeated first positive eigenvalues.

## Main Gradient Estimate

\[
|\nabla u(p)|\geq
\frac{\int_\Omega (1-|h_p(x)|^2)^2|\nabla u(x)|^2\,dx}
{1000\|u\|_{L^2(\Omega)}}>0.
\]

Here, \(h_p\) maps the domain conformally onto the unit disk, sending \(p\) to the origin.

## Mathematical Contributions

- Quantitative interior gradient bounds.
- Boundary-independent conformal analysis.
- Weighted elliptic comparison equations.
- Sobolev and spectral inequalities.
- Explicit construction of comparison data.
- Elimination of the original `build` assumption.

## Lean 4 Formalization

| Metric | Result |
|---|---:|
| Source lines | 8,897 |
| Kernel-replayed declarations | 1,375 |
| Theorem declarations | 995 |
| Compilation errors | 0 |
| Compilation warnings | 0 |
| Proof placeholders | 0 |
| Additional axioms | 0 |

The formalized gradient estimate depends on five analytic inputs, documented in the manuscript.

## Repository Contents

- `PlanarHotSpotsV3.pdf` — Academic manuscript.
- `PlanarHotSpotsV3.tex` — LaTeX source.
- `PlanarHotSpotsV3.lean` — Lean 4 formalization.

## Mathematical Areas

Spectral geometry, elliptic partial differential equations, conformal analysis, mathematical physics, and formal theorem proving.

## License

Apache License 2.0.
