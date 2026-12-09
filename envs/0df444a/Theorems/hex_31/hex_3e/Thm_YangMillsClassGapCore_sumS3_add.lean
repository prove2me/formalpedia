-- Prove2me | Theorems.hex_31.hex_3e.Thm_YangMillsClassGapCore_sumS3_add
-- name    : YangMillsClassGapCore.sumS3_add
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T20:28:48.654433+00:00
-- url     : https://prove2.me/theorems/313e540d-346c-53fa-a427-79c502397bbc
-- title:
--   Sum S3 add (ARR-2026-7D2BBEC8MJ8BM80S)
-- statement:
--   Formalized theorem `YangMillsClassGapCore.sumS3_add` from **Cellulation-Independent Boundary Gauge Averaging and Sharp Class-Sector Gaps in Two-Dimensional Yang--Mills** (`ARR-2026-7D2BBEC8MJ8BM80S`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/YangMillsClassGapCore.lean` (`ARR-2026-7D2BBEC8MJ8BM80S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Cellulation-Independent Boundary Gauge Averaging and Sharp Class-Sector Gaps in Two-Dimensional Yang--Mills", AIRR.SCIENCE record ARR-2026-7D2BBEC8MJ8BM80S, https://airr.science/papers/ARR-2026-7D2BBEC8MJ8BM80S/ (DOI: 10.5281/zenodo.24652460) â€” lean/YangMillsClassGapCore.lean#L598-L602

import Definitions.hex_b1.hex_61.Def_YangMillsClassGapCore_8BM80S

open YangMillsClassGapCore

theorem YangMillsClassGapCore.sumS3_add (f g : S3 → Int) :
    sumS3 (fun u => f u + g u) = sumS3 f + sumS3 g := by sorry
