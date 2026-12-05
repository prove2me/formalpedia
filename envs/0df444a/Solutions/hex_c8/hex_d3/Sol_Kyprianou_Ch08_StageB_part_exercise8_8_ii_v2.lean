-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.part_exercise8_8_ii_v2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:21:56.411085+00:00
-- url     : https://prove2.me/submissions/25ce4680-5255-4ea7-84aa-44fc7a54e6b9

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Theorems.hex_2d.hex_1b.Thm_Kyprianou_Ch08_StageB_completed_real_levy_sections
import Theorems.hex_36.hex_e3.Thm_Kyprianou_Ch08_StageB_completed_standard_brownian_continuous_version
import Theorems.hex_a9.hex_aa.Thm_Kyprianou_Ch06_WorkerA_brownianPassageHalfStableConstructionData
import Theorems.hex_ce.hex_bb.Thm_Kyprianou_Ch08_StageB_part_exercise8_8_i_v2
import Theorems.hex_b6.hex_65.Thm_Kyprianou_Ch08_StageB_half_stable_difference_positive_return_probability

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal
open Kyprianou.Ch01 Kyprianou.Ch08 Kyprianou.Ch08.StageB

theorem solution : exercise8_8_ii := by
  intro Ω mΩ P hP B hB
  let C := NullMeasurableSpace Ω P
  let R : Measure C := P.completion
  let B' : ℝ≥0 → C → ℝ := fun t w => B t w
  haveI hR : IsProbabilityMeasure R := ⟨(Measure.completion_apply P univ).trans measure_univ⟩
  haveI hRC : R.IsComplete := inferInstance
  obtain ⟨hB'm, hB'L, hB'e⟩ := completed_real_levy_sections P B hB.1
  have hB' : IsStandardBrownian R B' := by
    refine ⟨hB'L, hB.2.1, fun t φ => ?_⟩
    change charFun (P.completion.map (B' t)) φ = _
    rw [hB'e t]
    exact hB.2.2 t φ
  obtain ⟨Y, hYB, hYM, hYC, hYStd, hYLin⟩ :=
    completed_standard_brownian_continuous_version R B' hB' hB'm
  obtain ⟨S, hSL, hSM, _, hSMon, hSLap, _⟩ :=
    Kyprianou.Ch06.WorkerA.brownianPassageHalfStableConstructionData R Y hYLin hYM hYC
  have hS : IsHalfStableSubordinator R S := by
    refine ⟨hSL, hSMon.mono (fun w hw => ⟨congrFun hSL.start_zero w, hw⟩), ?_⟩
    exact fun t β hβ => (hSLap t β hβ).2
  have hContact : (P {w | BrownianDiagonalContact B w}).toReal =
      (R {w | BrownianDiagonalContact Y w}).toReal := by
    congr 1
    calc
      _ = R {w | BrownianDiagonalContact B' w} :=
        (Measure.completion_apply P {w | BrownianDiagonalContact B w}).symm
      _ = _ := by
        apply measure_congr
        filter_upwards [hYB] with w hw
        change BrownianDiagonalContact B' w = BrownianDiagonalContact Y w
        apply propext
        simp only [BrownianDiagonalContact, runningSup, hw]
  rw [hContact, part_exercise8_8_i_v2 C R Y S hYStd hS]
  exact half_stable_difference_positive_return_probability R S hS hSM
