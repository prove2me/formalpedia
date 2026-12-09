-- Prove2me | Theorems.hex_06.hex_a5.Thm_YangMillsClassGapCore_s3Mul_assoc
-- name    : YangMillsClassGapCore.s3Mul_assoc
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T20:29:06.010665+00:00
-- url     : https://prove2.me/theorems/06a54b23-218b-5e8f-86d5-c7d5a799a2c5
-- title:
--   S3 Mul assoc (ARR-2026-7D2BBEC8MJ8BM80S)
-- statement:
--   Formalized theorem `YangMillsClassGapCore.s3Mul_assoc` from **Cellulation-Independent Boundary Gauge Averaging and Sharp Class-Sector Gaps in Two-Dimensional Yang--Mills** (`ARR-2026-7D2BBEC8MJ8BM80S`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/YangMillsClassGapCore.lean` (`ARR-2026-7D2BBEC8MJ8BM80S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Cellulation-Independent Boundary Gauge Averaging and Sharp Class-Sector Gaps in Two-Dimensional Yang--Mills", AIRR.SCIENCE record ARR-2026-7D2BBEC8MJ8BM80S, https://airr.science/papers/ARR-2026-7D2BBEC8MJ8BM80S/ (DOI: 10.5281/zenodo.24652460) â€” lean/YangMillsClassGapCore.lean#L615-L616

import Definitions.hex_b1.hex_61.Def_YangMillsClassGapCore_8BM80S

open YangMillsClassGapCore

theorem YangMillsClassGapCore.s3Mul_assoc (a b c : S3) : s3Mul (s3Mul a b) c = s3Mul a (s3Mul b c) := by sorry
