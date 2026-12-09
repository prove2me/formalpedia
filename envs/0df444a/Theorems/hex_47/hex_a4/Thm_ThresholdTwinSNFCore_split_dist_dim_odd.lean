-- Prove2me | Theorems.hex_47.hex_a4.Thm_ThresholdTwinSNFCore_split_dist_dim_odd
-- name    : ThresholdTwinSNFCore.split_dist_dim_odd
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T11:39:02.870793+00:00
-- url     : https://prove2.me/theorems/47a44e3b-75a3-5706-88cc-43cb2b8e5791
-- title:
--   Split dist dim odd: 13. Complete split Distance dimension balance for odd b (a >= 2)
-- statement:
--   13. Complete split Distance dimension balance for odd b (a >= 2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ThresholdTwinSNFCore.split_dist_dim_odd` from `src/lean/ThresholdTwinSNFCore.lean` (`ARR-2026-2H0G6RG2DR8KBTMY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Threshold Graphs and Modular Blowups Across Adjacency, Seidel, Distance, and Laplacian Matrices", AIRR.SCIENCE record ARR-2026-2H0G6RG2DR8KBTMY, https://airr.science/papers/ARR-2026-2H0G6RG2DR8KBTMY/ â€” src/lean/ThresholdTwinSNFCore.lean#L106-L108

import Definitions.hex_bf.hex_9e.Def_ThresholdTwinSNFCore_8KBTMY

open ThresholdTwinSNFCore

theorem ThresholdTwinSNFCore.split_dist_dim_odd (a b : Nat) (ha : 2 ≤ a) :
    (b + 1) + (a - 2) + 1 = a + b := by sorry
