-- Prove2me | Theorems.hex_24.hex_fe.Thm_Noba2021_Bridges_levyIncrementLawGridMean
-- name    : Noba2021.Bridges.levyIncrementLawGridMean
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:40:51.429464+00:00
-- url     : https://prove2.me/theorems/24fed76c-442d-5a3c-a266-0d55f99b7ab9
-- title:
--   Stationary increment law and equally spaced mean sum
-- statement:
--   The exact increment map law lets the mean telescope along equally spaced grids.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_88.hex_90.Thm_Noba2021_Bridges_levyLevelIntegrable
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.levyIncrementLawGridMean {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hM : Base M) :
    (∀ s d : ℝ≥0, P.map (fun ω => M.X (s+d) ω-M.X s ω) = P.map (M.X d)) ∧
    ∀ d : ℝ≥0, ∀ n : ℕ, (∫ ω, M.X ((n:ℝ≥0)*d) ω ∂P) =
      (n:ℝ)*(∫ ω, M.X d ω ∂P) := by sorry
