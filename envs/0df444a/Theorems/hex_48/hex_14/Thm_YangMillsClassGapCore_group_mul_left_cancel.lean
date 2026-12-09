-- Prove2me | Theorems.hex_48.hex_14.Thm_YangMillsClassGapCore_group_mul_left_cancel
-- name    : YangMillsClassGapCore.group_mul_left_cancel
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T20:26:31.96268+00:00
-- url     : https://prove2.me/theorems/48149064-3116-5c11-82f4-3bf160dd1db9
-- title:
--   Group mul left cancel: Left cancellation in an abstract group
-- statement:
--   Left cancellation in an abstract group.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YangMillsClassGapCore.group_mul_left_cancel` from `lean/YangMillsClassGapCore.lean` (`ARR-2026-7D2BBEC8MJ8BM80S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Cellulation-Independent Boundary Gauge Averaging and Sharp Class-Sector Gaps in Two-Dimensional Yang--Mills", AIRR.SCIENCE record ARR-2026-7D2BBEC8MJ8BM80S, https://airr.science/papers/ARR-2026-7D2BBEC8MJ8BM80S/ (DOI: 10.5281/zenodo.24652460) â€” lean/YangMillsClassGapCore.lean#L44-L50

import Definitions.hex_b1.hex_61.Def_YangMillsClassGapCore_8BM80S

open YangMillsClassGapCore

theorem YangMillsClassGapCore.group_mul_left_cancel {G : Type} (grp : GroupOps G)
    {a b c : G} (h : grp.mul a b = grp.mul a c) : b = c := by sorry
