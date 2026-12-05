-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.sourceInfimumOccupationUpperStopSplitV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:43:57.66693+00:00
-- url     : https://prove2.me/submissions/07ddf995-73aa-4c62-b05d-a297e0c1a4fa

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_9e.hex_f5.Thm_Kyprianou_Ch08_StageB_sourceSNModelCompletionV1
import Theorems.hex_bd.hex_0c.Thm_Kyprianou_Ch08_StageB_realIntegralDescendsFromCompletionV1
import Theorems.hex_e1.hex_8c.Thm_Kyprianou_Ch08_StageB_completeInfimumOccupationUpperStopSplitV1

open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (q x a : ℝ)
    (hq : 0 < q) (ha : 0 < a) (hx : 0 ≤ x) (hxa : x < a)
    (Vx Va : Measure ℝ) (hVx : IsResolvent P (reflectAtInf D.X x) q Vx)
    (hVa : IsResolvent P (reflectAtInf D.X a) q Va) :
    ∃ U : Measure ℝ,
      IsInfimumReflectedPotential P D.X q x a U ∧
      U Set.univ < ⊤ ∧ U (Set.Icc 0 a)ᶜ = 0 ∧
        U + (ENNReal.ofReal (∫ ω, discountedAt q (reflectedInfExit D.X x a ω) ∂P)) • Va = Vx
 := by
  letI : IsProbabilityMeasure P.completion := ⟨by
    change P (Set.univ : Set Ω) = 1
    exact measure_univ⟩
  obtain ⟨Dc,hX,_,_⟩ := sourceSNModelCompletionV1 Ω P D
  have hV (V : Measure ℝ) (z : ℝ) (hV : IsResolvent P (reflectAtInf D.X z) q V) :
      IsResolvent P.completion (reflectAtInf Dc.X z) q V := by
    rw [hX]
    refine ⟨hV.1,fun B hB => ?_⟩
    rw [hV.2 B hB]
    apply lintegral_congr
    intro t
    apply congrArg (fun e : ℝ≥0∞ => ENNReal.ofReal (Real.exp (-q * (t : ℝ))) * e)
    exact (Measure.completion_apply P _).symm
  obtain ⟨hI,U,hU,hFin,hSupp,hEq⟩ :=
    completeInfimumOccupationUpperStopSplitV1 (NullMeasurableSpace Ω P) P.completion Dc q x a
      hq ha hx hxa Vx Va (hV Vx x hVx) (hV Va a hVa)
  rw [hX] at hI hU hEq
  have hCond := realIntegralDescendsFromCompletionV1 P
    (fun ω => discountedAt q (reflectedInfExit D.X x a ω)) hI
  rcases hU with ⟨hq',hx',hxa',ha',hU⟩
  refine ⟨U,⟨hq',hx',hxa',ha',?_⟩,hFin,hSupp,?_⟩
  · intro B hB
    rw [hU B hB]
    apply lintegral_congr
    intro t
    apply congrArg (fun e : ℝ≥0∞ => ENNReal.ofReal (Real.exp (-q * (t : ℝ))) * e)
    exact Measure.completion_apply P _
  · rw [← hCond.2]
    exact hEq
