-- Prove2me | Theorems.hex_40.hex_2e.Thm_Kyprianou_Ch06_Bridges_chapterSixRawNaturalRestrictedShiftLawV2
-- name    : Kyprianou.Ch06.Bridges.chapterSixRawNaturalRestrictedShiftLawV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:23:14.2593+00:00
-- url     : https://prove2.me/theorems/402eca0f-0bf9-5425-bf25-f27a72ced043
-- title:
--   Deterministic raw-natural-history shifted-path law for Chapter 6 Lévy processes
-- statement:
--   Normalize the process at time zero, transfer each raw-natural-history event through the common almost-sure version, apply the proved Chapter 3 deterministic restricted path law, and transfer the two pushforward measures back.
-- source:
--   Kyprianou (2006), Theorem 6.16

import Mathlib
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.chapterSixRawNaturalRestrictedShiftLawV2 {Omega : Type} [mOmega : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (s : NNReal) (A : Set Omega) (hA : MeasurableSet[PerfCorrMSQ.natFiltr X s] A) :
    Measure.map (fun w u => X (s+u) w-X s w) (P.restrict A) =
      P A • Measure.map (fun w u => X u w) P := by
  sorry
