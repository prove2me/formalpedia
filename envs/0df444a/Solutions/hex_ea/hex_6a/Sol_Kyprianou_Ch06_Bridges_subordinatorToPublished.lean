-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.subordinatorToPublished
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T11:49:24.068043+00:00
-- url     : https://prove2.me/submissions/23bc6a42-83bc-420f-be91-c80e225d4638

import Theorems.hex_a5.hex_44.Thm_Kyprianou_Ch06_realLevyComponentsToPublished
import Theorems.hex_06.hex_f9.Thm_Kyprianou_Ch06_zeroTimeNormalisationAeEq
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_fb.hex_2b.Def_Kyprianou_Ch03_IsSubordinator
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Transfer monotone Chapter 6 paths to the published scalar subordinator interface used throughout Chapter 5. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (h : Kyprianou.Ch06.IsSubordinatorProcess P X) :
    Kyprianou.Ch03.IsSubordinator P (fun t w => if t = 0 then 0 else X t w) := by
  rcases h with ⟨⟨hm,hz,hl,hi,hr⟩,hmono⟩
  refine ⟨Kyprianou.Ch06.realLevyComponentsToPublished P X hm hz hl hi hr,?_⟩
  filter_upwards [Kyprianou.Ch06.zeroTimeNormalisationAeEq P X hz,hmono] with w hw hm
  intro s t hst
  dsimp only
  rw [hw s,hw t]
  exact hm hst
