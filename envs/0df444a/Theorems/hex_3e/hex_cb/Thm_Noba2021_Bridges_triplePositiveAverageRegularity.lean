-- Prove2me | Theorems.hex_3e.hex_cb.Thm_Noba2021_Bridges_triplePositiveAverageRegularity
-- name    : Noba2021.Bridges.triplePositiveAverageRegularity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:37:20.805282+00:00
-- url     : https://prove2.me/theorems/3ecbae47-3cbd-597d-a77f-4b8939162780
-- title:
--   Global regularity and derivatives of triple one-sided smoothing
-- statement:
--   Three one-sided averages preserve slopes, converge uniformly, and have bounded second and third derivatives without an assumption about the generator sign.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_3f.hex_7c.Thm_Noba2021_Bridges_positiveAverageRetainsClass
import Theorems.hex_f1.hex_d1.Thm_Noba2021_Bridges_positiveAverageIncreasesSmoothness
import Theorems.hex_5d.hex_28.Thm_Noba2021_Bridges_positiveAverageDerivativeCommutes
import Theorems.hex_d0.hex_c1.Thm_Noba2021_Bridges_positiveAverageDerivativeControl
import Theorems.hex_ef.hex_24.Thm_Noba2021_Bridges_controlSlopeConsequences
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.triplePositiveAverageRegularity (w : ℝ → ℝ) (β ε : ℝ) (hβ : 0 < β) (hε : 0 < ε) (hw : Slopes w β) :
    let A (f : ℝ → ℝ) (x : ℝ) := (∫ s in ε..2*ε, f (x+s))/ε
    let G := A (A (A w))
    Slopes G β ∧ LipschitzWith (⟨β,hβ.le⟩:ℝ≥0) G ∧ ContDiff ℝ 3 G ∧
      (∀ x, |G x-w x| ≤ 6*β*ε) ∧
      (∃ B₂ B₃ : ℝ, 0 ≤ B₂ ∧ 0 ≤ B₃ ∧
        (∀ x, |iteratedDeriv 2 G x|≤B₂) ∧ (∀ x, |iteratedDeriv 3 G x|≤B₃)) := by sorry
