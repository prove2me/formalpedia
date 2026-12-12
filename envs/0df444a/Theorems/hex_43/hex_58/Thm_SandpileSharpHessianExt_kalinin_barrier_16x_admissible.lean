-- Prove2me | Theorems.hex_43.hex_58.Thm_SandpileSharpHessianExt_kalinin_barrier_16x_admissible
-- name    : SandpileSharpHessianExt.kalinin_barrier_16x_admissible
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:12:09.596099+00:00
-- url     : https://prove2.me/theorems/4358efc5-6a17-5070-a5af-fd82ffa5885f
-- title:
--   Kalinin barrier 16x admissible: Theorem 2.1(ii) (16x barrier / 8x barrier-ray spectral admissibility for Kalinin's family):
-- statement:
--   Theorem 2.1(ii) (16x barrier / 8x barrier-ray spectral admissibility for Kalinin's family):
--   `4 c + eps < S` (i.e. `c < 1/4` and barrier-ray minimum eigenvalue `-4c - eps > -1`) implies all four `P_2` conditions.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SandpileSharpHessianExt.kalinin_barrier_16x_admissible` from `lean/SandpileSharpHessianExt.lean` (`ARR-2026-72B3PH7T2B9EFAGT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Local Anisotropic Hessian Sharpness, Extended Asymmetric Obstruction Polytope, Quantitative Straight-Segment Criteria, and Higher-Dimensional Wedge Transfer for", AIRR.SCIENCE record ARR-2026-72B3PH7T2B9EFAGT, https://airr.science/papers/ARR-2026-72B3PH7T2B9EFAGT/ — lean/SandpileSharpHessianExt.lean#L282-L290

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt

theorem SandpileSharpHessianExt.kalinin_barrier_16x_admissible
    (S c ε : Int) (hε : 0 < ε) (h4c : 4 * c + ε < S) :
    let α := -2 * c
    let β := -2 * c - ε
    let γ := -2 * c
    (-S < 2 * α) ∧ (-S < 2 * γ) ∧ (-2 * S < α + γ + 2 * β) ∧ (0 < α + γ - 2 * β) := by sorry
