-- Prove2me | Theorems.hex_12.hex_ce.Thm_ThresholdTwinSNFCore_fib3_showcase_values
-- name    : ThresholdTwinSNFCore.fib3_showcase_values
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T11:38:42.1392+00:00
-- url     : https://prove2.me/theorems/12ce2032-a457-51e1-8d7e-9ffab5ee472e
-- title:
--   Fib3 showcase values: 10. Showcase values of every-third Fibonacci numbers F_2=1, F_5=5, F_8=21, F_14=377
-- statement:
--   10. Showcase values of every-third Fibonacci numbers F_2=1, F_5=5, F_8=21, F_14=377.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ThresholdTwinSNFCore.fib3_showcase_values` from `src/lean/ThresholdTwinSNFCore.lean` (`ARR-2026-2H0G6RG2DR8KBTMY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Threshold Graphs and Modular Blowups Across Adjacency, Seidel, Distance, and Laplacian Matrices", AIRR.SCIENCE record ARR-2026-2H0G6RG2DR8KBTMY, https://airr.science/papers/ARR-2026-2H0G6RG2DR8KBTMY/ â€” src/lean/ThresholdTwinSNFCore.lean#L80-L83

import Definitions.hex_bf.hex_9e.Def_ThresholdTwinSNFCore_8KBTMY

open ThresholdTwinSNFCore

theorem ThresholdTwinSNFCore.fib3_showcase_values :
    fib3 0 = 1 ∧ fib3 1 = 5 ∧ fib3 2 = 21 ∧ fib3 4 = 377 := by sorry
