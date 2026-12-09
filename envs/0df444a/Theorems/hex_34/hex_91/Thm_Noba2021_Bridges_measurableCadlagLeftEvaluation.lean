-- Prove2me | Theorems.hex_34.hex_91.Thm_Noba2021_Bridges_measurableCadlagLeftEvaluation
-- name    : Noba2021.Bridges.measurableCadlagLeftEvaluation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:27:21.403515+00:00
-- url     : https://prove2.me/theorems/3491e448-3be2-5407-af35-bd2db6fe1de2
-- title:
--   Joint measurable coordinate-path left-limit evaluation
-- statement:
--   Approach the marked time from below through measurable evaluation and recover the actual càdlàg left limit.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_b2.hex_32.Thm_Noba2021_Bridges_measurableCadlagPathEvaluation
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.measurableCadlagLeftEvaluation :
    ∃ V : (ℝ≥0 → ℝ) × ℝ≥0 → ℝ, Measurable V ∧
      ∀ p : ℝ≥0 → ℝ, (∀ t, ContinuousWithinAt p (Ici t) t) →
        ∀ t : ℝ≥0, 0<t → ∀ l : ℝ, Tendsto p (𝓝[<] t) (𝓝 l) → V (p,t)=l := by sorry
