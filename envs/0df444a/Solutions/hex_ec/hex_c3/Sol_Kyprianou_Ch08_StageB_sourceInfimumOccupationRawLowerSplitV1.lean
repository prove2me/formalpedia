-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.sourceInfimumOccupationRawLowerSplitV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:46:16.144177+00:00
-- url     : https://prove2.me/submissions/5d943f2c-e5c7-4336-a9f4-6eeea763dd26

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_9e.hex_f5.Thm_Kyprianou_Ch08_StageB_sourceSNModelCompletionV1
import Theorems.hex_bd.hex_0c.Thm_Kyprianou_Ch08_StageB_realIntegralDescendsFromCompletionV1
import Theorems.hex_37.hex_47.Thm_Kyprianou_Ch08_StageB_completeInfimumOccupationRawLowerSplitV1

open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (q x : ℝ) (hq : 0 < q) (hx : 0 ≤ x)
    (V₀ Vk : Measure ℝ) (hV₀ : IsResolvent P (reflectAtInf D.X 0) q V₀)
    (hVk : IsHalflineKilledResolvent P (shifted D.X x) q Vk) :
    IsResolvent P (reflectAtInf D.X x) q (Vk + ENNReal.ofReal (downExpectation P D.X q x) • V₀) := by
  letI : IsProbabilityMeasure P.completion := ⟨by
    change P (Set.univ : Set Ω) = 1
    exact measure_univ⟩
  obtain ⟨Dc,hX,_,_⟩ := sourceSNModelCompletionV1 Ω P D
  have hVc : IsResolvent P.completion (reflectAtInf Dc.X 0) q V₀ := by
    rw [hX]
    refine ⟨hV₀.1, fun B hB => ?_⟩
    rw [hV₀.2 B hB]
    apply lintegral_congr
    intro t
    apply congrArg (fun e : ℝ≥0∞ => ENNReal.ofReal (Real.exp (-q * (t : ℝ))) * e)
    exact (Measure.completion_apply P _).symm
  have hKc : IsHalflineKilledResolvent P.completion (shifted Dc.X x) q Vk := by
    rw [hX]
    refine ⟨hVk.1, fun B hB => ?_⟩
    rw [hVk.2 B hB]
    apply lintegral_congr
    intro t
    apply congrArg (fun e : ℝ≥0∞ => ENNReal.ofReal (Real.exp (-q * (t : ℝ))) * e)
    exact (Measure.completion_apply P _).symm
  obtain ⟨hI,hU⟩ := completeInfimumOccupationRawLowerSplitV1 (NullMeasurableSpace Ω P) P.completion
    Dc q x hq hx V₀ Vk hVc hKc
  rw [hX] at hI hU
  have hJ := realIntegralDescendsFromCompletionV1 P
    (fun ω => discountedAt q (tauMinus (shifted D.X x) 0 ω)) hI
  have hDown : downExpectation P.completion D.X q x = downExpectation P D.X q x := hJ.2
  rw [hDown] at hU
  refine ⟨hU.1,fun B hB => ?_⟩
  rw [hU.2 B hB]
  apply lintegral_congr
  intro t
  apply congrArg (fun e : ℝ≥0∞ => ENNReal.ofReal (Real.exp (-q * (t : ℝ))) * e)
  exact Measure.completion_apply P _
