-- Prove2me | Theorems.hex_35.hex_c0.Thm_YangMillsClassGapCore_sumS3_shift_right
-- name    : YangMillsClassGapCore.sumS3_shift_right
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T20:29:18.443141+00:00
-- url     : https://prove2.me/theorems/35c08e8e-341f-5031-87c2-91ba1cefb5ea
-- title:
--   Sum S3 shift right: Haar right-translation invariance of `sumS3`
-- statement:
--   Haar right-translation invariance of `sumS3`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YangMillsClassGapCore.sumS3_shift_right` from `lean/YangMillsClassGapCore.lean` (`ARR-2026-7D2BBEC8MJ8BM80S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Cellulation-Independent Boundary Gauge Averaging and Sharp Class-Sector Gaps in Two-Dimensional Yang--Mills", AIRR.SCIENCE record ARR-2026-7D2BBEC8MJ8BM80S, https://airr.science/papers/ARR-2026-7D2BBEC8MJ8BM80S/ (DOI: 10.5281/zenodo.24652460) â€” lean/YangMillsClassGapCore.lean#L625-L630

import Definitions.hex_b1.hex_61.Def_YangMillsClassGapCore_8BM80S

open YangMillsClassGapCore

theorem YangMillsClassGapCore.sumS3_shift_right (b : S3) (f : S3 → Int) :
    sumS3 (fun u => f (s3Mul u b)) = sumS3 f := by sorry
