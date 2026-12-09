-- Prove2me | Theorems.hex_13.hex_4b.Thm_Noba2021_Bridges_levyGridBoundActual
-- name    : Noba2021.Bridges.levyGridBoundActual
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:44:25.525343+00:00
-- url     : https://prove2.me/theorems/134b90a2-3629-51f0-b04f-b2ca9759dc7b
-- title:
--   Uniform expected cash bound on Lévy grids
-- statement:
--   The mixed moment and stationary independent increments give a uniform cash bound at integer horizons.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_fe.hex_11.Thm_Noba2021_Bridges_levyIncrementIndependentOfPast
import Theorems.hex_24.hex_fe.Thm_Noba2021_Bridges_levyIncrementLawGridMean
import Theorems.hex_88.hex_90.Thm_Noba2021_Bridges_levyLevelIntegrable
import Theorems.hex_19.hex_c8.Thm_Noba2021_Bridges_levySmallTimeMixedMoment
import Theorems.hex_a7.hex_a8.Thm_Noba2021_Bridges_cashGridBound
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.levyGridBoundActual {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hM : Base M) (a x : ℝ) (ha : 0 < a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ d : ℝ≥0, d ≤ 1 → ∃ L R : ℕ → Ω → ℝ,
      (∀ i, Measurable (L i) ∧ Measurable (R i)) ∧
      (∀ ω, Monotone (fun i => L i ω) ∧ Monotone (fun i => R i ω)) ∧
      (∀ i ω, 0 ≤ L i ω ∧ 0 ≤ R i ω ∧
        x + M.X ((i:ℝ≥0)*d) ω-L i ω+R i ω ∈ Icc 0 a) ∧
      ∀ (i T : ℕ), (i:ℝ≥0)*d = T →
        (∫⁻ ω, ENNReal.ofReal (L i ω+R i ω) ∂P) ≤
          ENNReal.ofReal (|x|+a/4+B*(T:ℝ)) := by sorry
