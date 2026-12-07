-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.levy_existence_from_expanded_triplet_exponent
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T10:50:38.888618+00:00
-- url     : https://prove2.me/submissions/b4c416ce-1fde-42a9-a40a-160dd45be89e

import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_80.hex_55.Def_LeanLevy_Levy_LevyKhintchine
import Definitions.hex_58.hex_fa.Def_LeanLevy_Levy_CompensatedIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction
import Theorems.hex_5b.hex_a6.Thm_Kyprianou_Ch01_levy_khintchine_process_existsTargetedV2

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (T : LevyKhintchineTriple) :
    ∃ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∃ (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ),
        IsProbabilityMeasure P ∧ IsLevyProcess X P ∧ (∀ t, Measurable (X t)) ∧
        ∀ (t : ℝ≥0) (ξ : ℝ), charFun (P.map (X t)) ξ =
          Complex.exp (((t : ℝ) : ℂ) *
            (Complex.I * ((T.drift * ξ : ℝ) : ℂ) -
              (((T.gaussianVariance : ℝ) * ξ ^ 2 / 2 : ℝ) : ℂ) +
              ∫ y, ProbabilityTheory.levyCompensatedIntegrand ξ y ∂T.levyMeasure)) := by
  exact Kyprianou.Ch01.levy_khintchine_process_existsTargetedV2 T
