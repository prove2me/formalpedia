-- Prove2me | Theorems.hex_43.hex_89.Thm_YangMillsClassGapCore_int_sq_nonneg
-- name    : YangMillsClassGapCore.int_sq_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T20:27:07.042381+00:00
-- url     : https://prove2.me/theorems/4389205a-e8b0-5328-b7be-488dcf368c80
-- title:
--   Int sq nonneg (ARR-2026-7D2BBEC8MJ8BM80S)
-- statement:
--   Formalized theorem `YangMillsClassGapCore.int_sq_nonneg` from **Cellulation-Independent Boundary Gauge Averaging and Sharp Class-Sector Gaps in Two-Dimensional Yang--Mills** (`ARR-2026-7D2BBEC8MJ8BM80S`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/YangMillsClassGapCore.lean` (`ARR-2026-7D2BBEC8MJ8BM80S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Cellulation-Independent Boundary Gauge Averaging and Sharp Class-Sector Gaps in Two-Dimensional Yang--Mills", AIRR.SCIENCE record ARR-2026-7D2BBEC8MJ8BM80S, https://airr.science/papers/ARR-2026-7D2BBEC8MJ8BM80S/ (DOI: 10.5281/zenodo.24652460) â€” lean/YangMillsClassGapCore.lean#L289-L296

import Definitions.hex_b1.hex_61.Def_YangMillsClassGapCore_8BM80S

open YangMillsClassGapCore

theorem YangMillsClassGapCore.int_sq_nonneg (x : Int) : 0 ≤ x * x := by sorry
