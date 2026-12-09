-- Prove2me | Theorems.hex_27.hex_ea.Thm_ThresholdTwinSNFCore_seidel_subdiag_unit
-- name    : ThresholdTwinSNFCore.seidel_subdiag_unit
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T11:38:13.237589+00:00
-- url     : https://prove2.me/theorems/27ea5cb4-ed94-50aa-bb51-030f00e699fd
-- title:
--   Seidel subdiag unit: 5. Seidel subdiagonal unit cancellation in row i + row (i-1): 2*m - (2*m - 1) = 1
-- statement:
--   5. Seidel subdiagonal unit cancellation in row i + row (i-1): 2*m - (2*m - 1) = 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ThresholdTwinSNFCore.seidel_subdiag_unit` from `src/lean/ThresholdTwinSNFCore.lean` (`ARR-2026-2H0G6RG2DR8KBTMY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Threshold Graphs and Modular Blowups Across Adjacency, Seidel, Distance, and Laplacian Matrices", AIRR.SCIENCE record ARR-2026-2H0G6RG2DR8KBTMY, https://airr.science/papers/ARR-2026-2H0G6RG2DR8KBTMY/ â€” src/lean/ThresholdTwinSNFCore.lean#L50-L52

import Definitions.hex_bf.hex_9e.Def_ThresholdTwinSNFCore_8KBTMY

open ThresholdTwinSNFCore

theorem ThresholdTwinSNFCore.seidel_subdiag_unit (m : Int) :
    2 * m - (2 * m - 1) = 1 := by sorry
