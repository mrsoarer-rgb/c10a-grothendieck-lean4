# Real Grothendieck Constant (`C_10a`) — Standalone Zero-Mathlib Lean 4.35.0 Formalization

Standalone, zero-import Lean `v4.35.0` formalization of the **central-interval rearrangement**, **infinite-dimensional tail Schur complement**, **dual-channel bridge square-loss**, **cubic Bernstein convex-hull**, **four-parity repair**, **universal `Z_7`/`Z_9` circle combinatorics**, **Taylor curvature**, **11-mode unit operator-norm**, and **exact margin core** underlying the real Grothendieck constant lower bound:

$$K_G^{\mathbb{R}} \;>\; \frac{250000000000}{140983471389} \;>\; 1.77325751406846.$$

- **Author:** Reid Ryo Kawane (ORCID: [0009-0001-5616-7112](https://orcid.org/0009-0001-5616-7112))
- **Companion Zenodo Preprint & Exact Verification Archive:** [doi:10.5281/zenodo.25249485](https://doi.org/10.5281/zenodo.25249485)
- **Optimization Constants Catalog PR:** [teorth/optimizationproblems#877](https://github.com/teorth/optimizationproblems/pull/877)
- **License:** Apache-2.0

## Formalized Target Theorems (20 Targets, Zero Mathlib, Zero `sorry`, Zero `native_decide`)

1. `C10aGrothendieckCore.int_sq_nonneg` — Nonnegativity of integer squares.
2. `C10aGrothendieckCore.int_mul_nonneg_of_three` — Nonnegativity of triple products.
3. `C10aGrothendieckCore.central_interval_inner_nonneg` — Inner central-interval rearrangement sign.
4. `C10aGrothendieckCore.central_interval_outer_nonneg` — Outer central-interval rearrangement sign.
5. `C10aGrothendieckCore.tail_schur_complement_identity` — Cleared-denominator tail Schur-complement identity.
6. `C10aGrothendieckCore.tail_schur_complement_scalar_ineq` — Scalar tail Schur-complement lower bound.
7. `C10aGrothendieckCore.tail_schur_complement_cauchy_schwarz` — Infinite-dimensional Cauchy–Schwarz tail Schur bound.
8. `C10aGrothendieckCore.bridge_square_loss_identity` — Exact dual-channel bridge polynomial identity.
9. `C10aGrothendieckCore.bridge_square_loss_ineq` — Dual-channel bridge square-loss inequality.
10. `C10aGrothendieckCore.cubic_monomial_to_bernstein_exact` — Exact monomial-to-Bernstein cubic basis identity.
11. `C10aGrothendieckCore.cubic_bernstein_convex_hull_bound` — Cubic Bernstein convex-hull upper bound on `[0, 1]`.
12. `C10aGrothendieckCore.four_parity_repair_bound` — Exact four-parity repair inequality across all 16 sign pairs.
13. `C10aGrothendieckCore.circle_N7_combinatorial_dichotomy` — Exhaustive `Z_7` 3-subset distance dichotomy (all 35 subsets).
14. `C10aGrothendieckCore.circle_N7_lower3_universal` — Universal `Z_7` angular pair-sum lower bound.
15. `C10aGrothendieckCore.circle_N9_combinatorial_trichotomy` — Exhaustive `Z_9` 4-subset distance trichotomy (all 126 subsets).
16. `C10aGrothendieckCore.circle_N9_lower4_universal` — Universal `Z_9` angular pair-sum lower bound.
17. `C10aGrothendieckCore.phi_3_10_u0_exact` — Exact leading Taylor constant `Phi_{3/10}(0) = 11/15`.
18. `C10aGrothendieckCore.phi_3_10_u1_exact` — Exact positive curvature `u^2` coefficient `17/750 > 0`.
19. `C10aGrothendieckCore.operator_norm_unit_certified` — Exact `||T|| = 1` operator-norm certification across all 11 odd modes.
20. `C10aGrothendieckCore.c10a_world_record_strict_margin` — Exact record dominance `> 1.77325751406846` (`+7.215443e-6` over `[Gu2026]`).

## Scope Boundary

This Lean 4 repository formally verifies all 20 algebraic, spectral, Bernstein, circle-combinatorial, operator-norm, and exact margin theorems. The continuum Gaussian-integral evaluation of the exponential heat-evolution kernel is certified independently across architectures by exact zero-float interval checkers in [doi:10.5281/zenodo.25249485](https://doi.org/10.5281/zenodo.25249485).

## Local Verification

```bash
cd lean
lake build PalomarChallenge PalomarSolution
lake comparator --config=comparator.json --paranoid
```
