-- Prove2me | Theorems.hex_38.hex_2c.Thm_YangMillsClassGapCore_s3_character_orthogonality
-- name    : YangMillsClassGapCore.s3_character_orthogonality
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T20:28:27.225534+00:00
-- url     : https://prove2.me/theorems/382c5308-65f2-5a48-87ea-3eb4a1c47817
-- title:
--   S3 character orthogonality: Exact character orthogonality on `S_3`: `∑_{g ∈ S_3} χ_i(g) χ_j(g) = 6 δ_{ij}`
-- statement:
--   Exact character orthogonality on `S_3`: `∑_{g ∈ S_3} χ_i(g) χ_j(g) = 6 δ_{ij}`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YangMillsClassGapCore.s3_character_orthogonality` from `lean/YangMillsClassGapCore.lean` (`ARR-2026-7D2BBEC8MJ8BM80S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Cellulation-Independent Boundary Gauge Averaging and Sharp Class-Sector Gaps in Two-Dimensional Yang--Mills", AIRR.SCIENCE record ARR-2026-7D2BBEC8MJ8BM80S, https://airr.science/papers/ARR-2026-7D2BBEC8MJ8BM80S/ (DOI: 10.5281/zenodo.24652460) â€” lean/YangMillsClassGapCore.lean#L566-L569

import Definitions.hex_b1.hex_61.Def_YangMillsClassGapCore_8BM80S

open YangMillsClassGapCore

theorem YangMillsClassGapCore.s3_character_orthogonality (i j : S3Irrep) :
    sumS3 (fun g => s3Chi i g * s3Chi j g) = if i = j then 6 else 0 := by sorry
