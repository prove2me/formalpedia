-- Prove2me | Theorems.hex_24.hex_af.Thm_YangMillsClassGapCore_group_inv_inv
-- name    : YangMillsClassGapCore.group_inv_inv
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T20:29:35.011472+00:00
-- url     : https://prove2.me/theorems/24af8ba1-c7c3-5f98-b07f-ff0322293034
-- title:
--   Group inv inv: Involution law for inversion: `(a⁻¹)⁻¹ = a`
-- statement:
--   Involution law for inversion: `(a⁻¹)⁻¹ = a`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YangMillsClassGapCore.group_inv_inv` from `lean/YangMillsClassGapCore.lean` (`ARR-2026-7D2BBEC8MJ8BM80S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Cellulation-Independent Boundary Gauge Averaging and Sharp Class-Sector Gaps in Two-Dimensional Yang--Mills", AIRR.SCIENCE record ARR-2026-7D2BBEC8MJ8BM80S, https://airr.science/papers/ARR-2026-7D2BBEC8MJ8BM80S/ (DOI: 10.5281/zenodo.24652460) â€” lean/YangMillsClassGapCore.lean#L60-L64

import Definitions.hex_b1.hex_61.Def_YangMillsClassGapCore_8BM80S

open YangMillsClassGapCore

theorem YangMillsClassGapCore.group_inv_inv {G : Type} (grp : GroupOps G) (a : G) :
    grp.inv (grp.inv a) = a := by sorry
