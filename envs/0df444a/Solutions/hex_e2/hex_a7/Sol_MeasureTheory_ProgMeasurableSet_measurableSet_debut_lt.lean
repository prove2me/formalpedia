-- Prove2me | solution 1 for MeasureTheory.ProgMeasurableSet.measurableSet_debut_lt
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:45:41.192564+00:00
-- url     : https://prove2.me/submissions/2e899766-89da-4abf-9891-642a1a7b25a6

import Definitions.hex_e0.hex_52.Def_BrownianMotion_Choquet_Debut_F001
import Definitions.hex_db.hex_2b.Def_BrownianMotion_Choquet_Debut_F002
import Theorems.hex_6b.hex_ef.Thm_MeasurableSet_nullMeasurableSet_snd
import Theorems.hex_ab.hex_60.Thm_MeasureTheory_IsMeasurableAnalytic_nullMeasurableSet_snd
import Theorems.hex_55.hex_86.Thm_MeasureTheory_IsPavingAnalytic_nullMeasurableSet_snd
import Theorems.hex_09.hex_bf.Thm_MeasureTheory_ProgMeasurableSet_measurableSet_inter_Ico
import Theorems.hex_09.hex_c7.Thm_MeasureTheory_setOf_debut_lt_eq
open Filter
open scoped ENNReal NNReal Topology
open MeasureTheory
variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
theorem solution
    [ConditionallyCompleteLinearOrder ι]
    [TopologicalSpace ι] [OrderTopology ι] [MeasurableSpace ι] [PolishSpace ι] [BorelSpace ι]
    (P : Measure Ω) [SFinite P] {𝓕 : Filtration ι mΩ} [𝓕.IsComplete P]
    {E : Set (ι × Ω)} (hE : ProgMeasurableSet E 𝓕) (n s : ι) :
    MeasurableSet[𝓕 s] {ω | debut E n ω < s} := by
  rw [setOf_debut_lt_eq]
  refine NullMeasurableSet.measurable_of_complete (m0 := 𝓕 s) (μ := P.toFinite.trim (𝓕.le s)) ?_
  refine MeasurableSet.nullMeasurableSet_snd ?_ (P.toFinite.trim (𝓕.le s))
  exact hE.measurableSet_inter_Ico n s
