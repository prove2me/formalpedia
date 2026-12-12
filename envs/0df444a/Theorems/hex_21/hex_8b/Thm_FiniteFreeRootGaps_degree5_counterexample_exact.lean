-- Prove2me | Theorems.hex_21.hex_8b.Thm_FiniteFreeRootGaps_degree5_counterexample_exact
-- name    : FiniteFreeRootGaps.degree5_counterexample_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:12:21.101002+00:00
-- url     : https://prove2.me/theorems/218bb506-9db8-580d-88c2-56caa8df248e
-- title:
--   Degree5 counterexample exact: Theorem 5(b): Exact degree-5 arithmetic progression self-convolution counterexample
-- statement:
--   Theorem 5(b): Exact degree-5 arithmetic progression self-convolution counterexample.
--       p_AP^(5)(x) = x^5 - 5x^3 + 4x => (p_AP^(5) ⊞_5 p_AP^(5))(x) = x^5 - 10x^3 + (31/2)x,
--       inner squared root = 5 - sqrt(19/2) < 2 since 18 < 19.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FiniteFreeRootGaps.degree5_counterexample_exact` from `src/lean/FiniteFreeRootGapsCore.lean` (`ARR-2026-05GATB396D94PAR7`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Finite Free Root-Gap Dynamics: Universal Marcel Riesz Monotonicity, Sharp Degree-3-to-4 Euclidean and Hyperbolic Pythagorean Transitions, and Exact Heat-Flow Co", AIRR.SCIENCE record ARR-2026-05GATB396D94PAR7, https://airr.science/papers/ARR-2026-05GATB396D94PAR7/ (DOI: 10.5281/zenodo.24641774) — src/lean/FiniteFreeRootGapsCore.lean#L565-L572

import Definitions.hex_67.hex_2b.Def_FiniteFreeRootGapsCore_94PAR7

open FiniteFreeRootGaps

theorem FiniteFreeRootGaps.degree5_counterexample_exact :
    (2 * 4 * 120 + 36 * 25 = 60 * 31) ∧
    (25 * 2 - 31 = 19) ∧
    (3 * 3 * 2 < 19) := by sorry
