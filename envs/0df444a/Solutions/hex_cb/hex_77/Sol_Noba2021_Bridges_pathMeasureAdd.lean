-- Prove2me | solution 1 for Noba2021.Bridges.pathMeasureAdd
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:46:39.785259+00:00
-- url     : https://prove2.me/submissions/0faad7f3-56d7-472a-9ba9-e8ffc4900715

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_1c.hex_89.Thm_Noba2021_Bridges_policyRegulatorStieltjes
import Theorems.hex_ba.hex_48.Thm_Noba2021_Bridges_atomStieltjesBridge
import Mathlib
open MeasureTheory Set Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (A C : ℝ≥0 → ℝ)
    (hA : Monotone A) (hA0 : 0 ≤ A 0) (hAr : ∀ t, ContinuousWithinAt A (Ici t) t)
    (hC : Monotone C) (hC0 : 0 ≤ C 0) (hCr : ∀ t, ContinuousWithinAt C (Ici t) t)
    : pathMeasure (fun t => A t+C t) = pathMeasure A + pathMeasure C := by
  obtain ⟨U,hU0,hU,hUm⟩ := Noba2021.Bridges.policyRegulatorStieltjes A hA hA0 hAr
  obtain ⟨S,hS0,hS,hSm⟩ := Noba2021.Bridges.policyRegulatorStieltjes C hC hC0 hCr
  have hZ (t : ℝ) (ht : t < 0) : (U+S) t = 0 := by
    change U t + S t = 0
    rw [hU0 t ht,hS0 t ht,add_zero]
  have hEq : (fun t : ℝ≥0 => (U+S) (t:ℝ)) = fun t => A t + C t := by
    funext t
    change U (t:ℝ) + S (t:ℝ) = A t + C t
    rw [hU t,hS t]
  have hp := (Noba2021.Bridges.atomStieltjesBridge (U+S) hZ).1
  rw [hEq,StieltjesFunction.measure_add,hUm,hSm] at hp
  exact hp
