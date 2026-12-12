-- Prove2me | Theorems.hex_1c.hex_79.Thm_SandpileSharpHessianExt_nonneg_of_gt_neg_two_S
-- name    : SandpileSharpHessianExt.nonneg_of_gt_neg_two_S
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:11:48.786157+00:00
-- url     : https://prove2.me/theorems/1c7937a9-f99b-5e55-9859-b271b9d86589
-- title:
--   Nonneg of gt neg two S (ARR-2026-72B3PH7T2B9EFAGT)
-- statement:
--   Formalized theorem `SandpileSharpHessianExt.nonneg_of_gt_neg_two_S` from **Local Anisotropic Hessian Sharpness, Extended Asymmetric Obstruction Polytope, Quantitative Straight-Segment Criteria, and Higher-Dimensional Wedge Transfer for Abelian Sandpiles** (`ARR-2026-72B3PH7T2B9EFAGT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/SandpileSharpHessianExt.lean` (`ARR-2026-72B3PH7T2B9EFAGT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Local Anisotropic Hessian Sharpness, Extended Asymmetric Obstruction Polytope, Quantitative Straight-Segment Criteria, and Higher-Dimensional Wedge Transfer for", AIRR.SCIENCE record ARR-2026-72B3PH7T2B9EFAGT, https://airr.science/papers/ARR-2026-72B3PH7T2B9EFAGT/ — lean/SandpileSharpHessianExt.lean#L125-L129

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt

theorem SandpileSharpHessianExt.nonneg_of_gt_neg_two_S {S m : Int} (hS : 1 ≤ S) (hm : -2 * S < 2 * S * m) : 0 ≤ m := by sorry
