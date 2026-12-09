-- Prove2me | Theorems.hex_35.hex_c5.Thm_ThresholdTwinSNFCore_seidel_superdiag_unit
-- name    : ThresholdTwinSNFCore.seidel_superdiag_unit
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T11:38:04.880232+00:00
-- url     : https://prove2.me/theorems/35c5bf79-4add-5f78-ba17-76f1e90f44d9
-- title:
--   Seidel superdiag unit: 4. Seidel superdiagonal unit cancellation: e_j * m - e_j * (m - 1) = e_j
-- statement:
--   4. Seidel superdiagonal unit cancellation: e_j * m - e_j * (m - 1) = e_j.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ThresholdTwinSNFCore.seidel_superdiag_unit` from `src/lean/ThresholdTwinSNFCore.lean` (`ARR-2026-2H0G6RG2DR8KBTMY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Threshold Graphs and Modular Blowups Across Adjacency, Seidel, Distance, and Laplacian Matrices", AIRR.SCIENCE record ARR-2026-2H0G6RG2DR8KBTMY, https://airr.science/papers/ARR-2026-2H0G6RG2DR8KBTMY/ â€” src/lean/ThresholdTwinSNFCore.lean#L43-L48

import Definitions.hex_bf.hex_9e.Def_ThresholdTwinSNFCore_8KBTMY

open ThresholdTwinSNFCore

theorem ThresholdTwinSNFCore.seidel_superdiag_unit (e m : Int) :
    e * m - e * (m - 1) = e := by sorry
