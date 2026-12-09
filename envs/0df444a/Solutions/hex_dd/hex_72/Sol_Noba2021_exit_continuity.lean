-- Prove2me | solution 1 for Noba2021.exit_continuity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:48:46.327654+00:00
-- url     : https://prove2.me/submissions/e0c9af15-531f-408c-ad4d-bdeb14e9e031

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_72.hex_bd.Thm_Noba2021_Bridges_exitPayoffsMonotone
import Theorems.hex_10.hex_22.Thm_Noba2021_Bridges_exitAEContinuityFromMonotone
import Theorems.hex_b5.hex_23.Thm_Noba2021_Bridges_ubvExitTransformsContinuous
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (_hM : Base M) (q : ℝ) (hq : 0 < q) (a : ℝ) (ha : 0 < a) :
    Monotone (phiUp M q a) ∧ Antitone (phiDown M q a) ∧
    (∀ᵐ x ∂volume.restrict (Icc 0 a), ContinuousWithinAt (phiUp M q a) (Icc 0 a) x ∧
      ContinuousWithinAt (phiDown M q a) (Icc 0 a) x) ∧
    (¬ BV M → ContinuousOn (phiUp M q a) (Icc 0 a) ∧ ContinuousOn (phiDown M q a) (Icc 0 a)) := by
  obtain ⟨hu,hd⟩ := Noba2021.Bridges.exitPayoffsMonotone M q a hq.le
  exact ⟨hu,hd,Noba2021.Bridges.exitAEContinuityFromMonotone _ _ a hu hd,
    Noba2021.Bridges.ubvExitTransformsContinuous M q a hq ha⟩
