-- Prove2me | Theorems.hex_2c.hex_97.Thm_YangMillsClassGapCore_sumS3_shift_left
-- name    : YangMillsClassGapCore.sumS3_shift_left
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T20:29:12.576304+00:00
-- url     : https://prove2.me/theorems/2c9727b4-69b4-5aec-aa62-86a3cf7e7315
-- title:
--   Sum S3 shift left: Haar left-translation invariance of `sumS3`
-- statement:
--   Haar left-translation invariance of `sumS3`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YangMillsClassGapCore.sumS3_shift_left` from `lean/YangMillsClassGapCore.lean` (`ARR-2026-7D2BBEC8MJ8BM80S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Cellulation-Independent Boundary Gauge Averaging and Sharp Class-Sector Gaps in Two-Dimensional Yang--Mills", AIRR.SCIENCE record ARR-2026-7D2BBEC8MJ8BM80S, https://airr.science/papers/ARR-2026-7D2BBEC8MJ8BM80S/ (DOI: 10.5281/zenodo.24652460) â€” lean/YangMillsClassGapCore.lean#L618-L623

import Definitions.hex_b1.hex_61.Def_YangMillsClassGapCore_8BM80S

open YangMillsClassGapCore

theorem YangMillsClassGapCore.sumS3_shift_left (a : S3) (f : S3 → Int) :
    sumS3 (fun u => f (s3Mul a u)) = sumS3 f := by sorry
