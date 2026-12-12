-- Prove2me | Theorems.hex_0b.hex_81.Thm_SandpileSharpHessianExt_pos_of_gt_zero_two_S
-- name    : SandpileSharpHessianExt.pos_of_gt_zero_two_S
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:12:00.94227+00:00
-- url     : https://prove2.me/theorems/0b81ade3-8840-53c7-bcdc-afd15e27c663
-- title:
--   Pos of gt zero two S (ARR-2026-72B3PH7T2B9EFAGT)
-- statement:
--   Formalized theorem `SandpileSharpHessianExt.pos_of_gt_zero_two_S` from **Local Anisotropic Hessian Sharpness, Extended Asymmetric Obstruction Polytope, Quantitative Straight-Segment Criteria, and Higher-Dimensional Wedge Transfer for Abelian Sandpiles** (`ARR-2026-72B3PH7T2B9EFAGT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/SandpileSharpHessianExt.lean` (`ARR-2026-72B3PH7T2B9EFAGT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Local Anisotropic Hessian Sharpness, Extended Asymmetric Obstruction Polytope, Quantitative Straight-Segment Criteria, and Higher-Dimensional Wedge Transfer for", AIRR.SCIENCE record ARR-2026-72B3PH7T2B9EFAGT, https://airr.science/papers/ARR-2026-72B3PH7T2B9EFAGT/ — lean/SandpileSharpHessianExt.lean#L131-L135

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt

theorem SandpileSharpHessianExt.pos_of_gt_zero_two_S {S m : Int} (hS : 1 ≤ S) (hm : 0 < 2 * S * m) : 1 ≤ m := by sorry
