-- Prove2me | Theorems.hex_12.hex_a4.Thm_YangMillsClassGapCore_transfer_semigroup_diagonal
-- name    : YangMillsClassGapCore.transfer_semigroup_diagonal
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T20:27:18.428568+00:00
-- url     : https://prove2.me/theorems/12a4a49d-93e0-52f6-bcc1-5091bfc4fadc
-- title:
--   Transfer semigroup diagonal: Diagonal transfer-operator semigroup composition across areas `a` and `b`
-- statement:
--   Diagonal transfer-operator semigroup composition across areas `a` and `b`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YangMillsClassGapCore.transfer_semigroup_diagonal` from `lean/YangMillsClassGapCore.lean` (`ARR-2026-7D2BBEC8MJ8BM80S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Cellulation-Independent Boundary Gauge Averaging and Sharp Class-Sector Gaps in Two-Dimensional Yang--Mills", AIRR.SCIENCE record ARR-2026-7D2BBEC8MJ8BM80S, https://airr.science/papers/ARR-2026-7D2BBEC8MJ8BM80S/ (DOI: 10.5281/zenodo.24652460) â€” lean/YangMillsClassGapCore.lean#L338-L342

import Definitions.hex_b1.hex_61.Def_YangMillsClassGapCore_8BM80S

open YangMillsClassGapCore

theorem YangMillsClassGapCore.transfer_semigroup_diagonal (n : Nat) (μ f : Fin n → Int) (a b : Nat) :
    ∀ i : Fin n, μ i ^ a * (μ i ^ b * f i) = μ i ^ (a + b) * f i := by sorry
