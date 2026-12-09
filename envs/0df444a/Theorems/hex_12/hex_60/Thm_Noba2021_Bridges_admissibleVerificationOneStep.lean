-- Prove2me | Theorems.hex_12.hex_60.Thm_Noba2021_Bridges_admissibleVerificationOneStep
-- name    : Noba2021.Bridges.admissibleVerificationOneStep
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:49:12.383315+00:00
-- url     : https://prove2.me/theorems/126061e1-6660-5c48-a49c-06b4ac4899ce
-- title:
--   One-step finite verification from a discounted transition bound
-- statement:
--   Condition on the present reserve, use independent increments, and subtract the expected dividend while adding the capital cost.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_88.hex_90.Thm_Noba2021_Bridges_levyLevelIntegrable
import Theorems.hex_fe.hex_11.Thm_Noba2021_Bridges_levyIncrementIndependentOfPast
import Theorems.hex_24.hex_fe.Thm_Noba2021_Bridges_levyIncrementLawGridMean
import Theorems.hex_7e.hex_bf.Thm_Noba2021_Bridges_admissibleFiniteCashIntegrable
import Theorems.hex_ef.hex_24.Thm_Noba2021_Bridges_controlSlopeConsequences
import Theorems.hex_f1.hex_8e.Thm_Noba2021_Bridges_independentAdditiveTransition
import Theorems.hex_34.hex_47.Thm_Noba2021_Bridges_lipschitzAdditiveTransition
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.admissibleVerificationOneStep {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (q x β : ℝ) (hq : 0 ≤ q) (hβ : 0 ≤ β) (π : Policy Ω) (hπ : Admissible M q x π)
    (w : ℝ → ℝ) (hs : Slopes w β) (s d : ℝ≥0) (E : ℝ)
    (hStep : ∀ y ≥ 0, (∫ ω, w (y+M.X d ω) ∂P) ≤
      Real.exp (q*(d:ℝ))*(w y+E)) :
    let U := reserve M x π;
    let B (t : ℝ≥0) := Real.exp (-q*(t:ℝ));
    B (s+d)*((∫ ω, w (U (s+d) ω) ∂P) + (∫ ω, π.L (s+d) ω-π.L s ω ∂P) -
       β*(∫ ω, π.R (s+d) ω-π.R s ω ∂P)) ≤ B s*((∫ ω, w (U s ω) ∂P)+E) := by sorry
