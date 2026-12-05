-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.completeInfimumOccupationUpperStopSplitV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:41:38.66368+00:00
-- url     : https://prove2.me/submissions/49f531e3-cf4d-4d4d-ab30-b6c161654548

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_66.hex_11.Thm_Kyprianou_Ch08_StageB_sourceInfimumUpperStopGeometryCompleteV1
import Theorems.hex_97.hex_58.Thm_Kyprianou_Ch08_StageB_stoppedInfimumReflectedOccupationSplitV1

open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    [P.IsComplete] (D : SpectrallyNegativeModel Ω P) (q x a : ℝ)
    (hq : 0 < q) (ha : 0 < a) (hx : 0 ≤ x) (hxa : x < a)
    (Vx Va : Measure ℝ) (hVx : IsResolvent P (reflectAtInf D.X x) q Vx)
    (hVa : IsResolvent P (reflectAtInf D.X a) q Va) :
    Integrable (fun ω => discountedAt q (reflectedInfExit D.X x a ω)) P ∧
    ∃ U : Measure ℝ,
      IsInfimumReflectedPotential P D.X q x a U ∧
      U Set.univ < ⊤ ∧ U (Set.Icc 0 a)ᶜ = 0 ∧
        U + (ENNReal.ofReal (∫ ω, discountedAt q (reflectedInfExit D.X x a ω) ∂P)) • Va = Vx := by
  obtain ⟨⟨F,hF,hXm,hStop⟩,hGeo⟩ := sourceInfimumUpperStopGeometryCompleteV1 Ω P D x a ha hx hxa
  let τ := reflectedInfExit D.X x a
  obtain ⟨hI,U,hBefore,hFin,hSupp,hSplit⟩ := stoppedInfimumReflectedOccupationSplitV1
    Ω P D.X D.levy F hF hXm τ hStop q x a hq hx ha.le (Icc 0 a) measurableSet_Icc
    (hGeo.mono fun _ h => h.1) (hGeo.mono fun _ h => h.2) Va hVa
  refine ⟨hI,U,⟨hq.le,hx,hxa.le,ha,hBefore⟩,hFin,hSupp,?_⟩
  ext A hA
  rw [hVx.2 A hA, hSplit A hA]
  rfl
