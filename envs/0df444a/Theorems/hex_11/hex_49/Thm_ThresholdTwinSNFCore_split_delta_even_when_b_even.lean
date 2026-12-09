-- Prove2me | Theorems.hex_11.hex_49.Thm_ThresholdTwinSNFCore_split_delta_even_when_b_even
-- name    : ThresholdTwinSNFCore.split_delta_even_when_b_even
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T11:38:54.208623+00:00
-- url     : https://prove2.me/theorems/11492797-4d04-50d7-8b6f-7792158a82ad
-- title:
--   Split delta even when b even: 12. Parity of split determinant factor when b is even: 2 | (a*b - 2*a - 2*b + 2)
-- statement:
--   12. Parity of split determinant factor when b is even: 2 | (a*b - 2*a - 2*b + 2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ThresholdTwinSNFCore.split_delta_even_when_b_even` from `src/lean/ThresholdTwinSNFCore.lean` (`ARR-2026-2H0G6RG2DR8KBTMY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Threshold Graphs and Modular Blowups Across Adjacency, Seidel, Distance, and Laplacian Matrices", AIRR.SCIENCE record ARR-2026-2H0G6RG2DR8KBTMY, https://airr.science/papers/ARR-2026-2H0G6RG2DR8KBTMY/ â€” src/lean/ThresholdTwinSNFCore.lean#L98-L104

import Definitions.hex_bf.hex_9e.Def_ThresholdTwinSNFCore_8KBTMY

open ThresholdTwinSNFCore

theorem ThresholdTwinSNFCore.split_delta_even_when_b_even (a k : Int) :
    (a * (2 * k) - 2 * a - 2 * (2 * k) + 2) % 2 = 0 := by sorry
