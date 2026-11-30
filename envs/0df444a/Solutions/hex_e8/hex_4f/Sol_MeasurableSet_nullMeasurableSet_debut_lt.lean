-- Prove2me | solution 1 for MeasurableSet.nullMeasurableSet_debut_lt
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:06:23.712126+00:00
-- url     : https://prove2.me/submissions/c25567a4-8f36-40fa-95d8-df226f8cd995

import Theorems.hex_1d.hex_0c.Thm_MeasurableSet_nullMeasurableSet_fst
import Theorems.hex_6b.hex_ef.Thm_MeasurableSet_nullMeasurableSet_snd
import Theorems.hex_45.hex_a8.Thm_MeasureTheory_Capacity_capacityOf_eq_coe
import Theorems.hex_4a.hex_6d.Thm_MeasureTheory_Capacity_compFst_apply
import Theorems.hex_be.hex_f1.Thm_MeasureTheory_Capacity_mono
import Theorems.hex_e9.hex_d7.Thm_MeasureTheory_Filtration_Ioc_prod_mem_predictableRectangles
import Theorems.hex_ab.hex_10.Thm_MeasureTheory_Filtration_IsComplete_isComplete_measure
import Theorems.hex_1a.hex_8a.Thm_MeasureTheory_Filtration_IsComplete_measurableSet_of_ae_eq
import Theorems.hex_14.hex_af.Thm_MeasureTheory_Filtration_IsComplete_of_absolutelyContinuous
import Theorems.hex_5a.hex_ae.Thm_MeasureTheory_Filtration_isSetSemiring_predictableRectangles
import Theorems.hex_2e.hex_ed.Thm_MeasureTheory_Filtration_predictable_le_prod
import Theorems.hex_8d.hex_75.Thm_MeasureTheory_Filtration_singletonBot_prod_mem_predictableRectangles
import Theorems.hex_5c.hex_e4.Thm_MeasureTheory_IsCapacitable_fst
import Theorems.hex_29.hex_03.Thm_MeasureTheory_IsMeasurableAnalytic_nullMeasurableSet
import Theorems.hex_1e.hex_a3.Thm_MeasureTheory_IsMeasurableAnalytic_nullMeasurableSet_fst
import Theorems.hex_ab.hex_60.Thm_MeasureTheory_IsMeasurableAnalytic_nullMeasurableSet_snd
import Theorems.hex_65.hex_4c.Thm_MeasureTheory_IsPavingAnalyticFor_isCapacitable
import Theorems.hex_6b.hex_cc.Thm_MeasureTheory_IsPavingAnalytic_isCapacitable
import Theorems.hex_ea.hex_0c.Thm_MeasureTheory_IsPavingAnalytic_nullMeasurableSet
import Theorems.hex_e0.hex_fe.Thm_MeasureTheory_IsPavingAnalytic_nullMeasurableSet_debut_lt
import Theorems.hex_81.hex_c6.Thm_MeasureTheory_IsPavingAnalytic_nullMeasurableSet_fst
import Theorems.hex_55.hex_86.Thm_MeasureTheory_IsPavingAnalytic_nullMeasurableSet_snd
import Theorems.hex_f1.hex_c1.Thm_MeasureTheory_IsStronglyPredictable_const
import Theorems.hex_20.hex_a4.Thm_MeasureTheory_IsStronglyPredictable_indicator_of_bot
import Theorems.hex_e8.hex_6d.Thm_MeasureTheory_IsStronglyPredictable_stoppedProcess
import Theorems.hex_55.hex_a3.Thm_MeasureTheory_Measure_capacity_apply
import Theorems.hex_a7.hex_2d.Thm_MeasureTheory_Measure_isCapacitable_capacity_iff
import Theorems.hex_cb.hex_31.Thm_MeasureTheory_StronglyAdapted_isStronglyPredictable_of_leftContinuous
import Theorems.hex_53.hex_35.Thm_MeasureTheory_capacity_iInter
import Theorems.hex_18.hex_4c.Thm_MeasureTheory_capacity_iUnion
import Theorems.hex_fe.hex_1e.Thm_MeasureTheory_continuousWithinAt_indicator_coe_le
import Theorems.hex_a5.hex_5f.Thm_MeasureTheory_continuousWithinAt_indicator_lt_coe
import Theorems.hex_8e.hex_fa.Thm_MeasureTheory_fst_image_mem_countableInfClosure
import Theorems.hex_1f.hex_d5.Thm_MeasureTheory_isCapacitable_of_mem
import Theorems.hex_51.hex_a4.Thm_MeasureTheory_isCapacitable_of_mem_countableInfClosure_countableSupClosure
import Theorems.hex_65.hex_25.Thm_MeasureTheory_measurableSet_predictable_Iic_prod
import Theorems.hex_94.hex_8c.Thm_MeasureTheory_measurableSet_predictable_univ_prod
import Theorems.hex_09.hex_c7.Thm_MeasureTheory_setOf_debut_lt_eq
import Definitions.hex_e0.hex_52.Def_BrownianMotion_Choquet_Debut_F001

/-
Copyright (c) 2025 Lorenzo Luccioli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lorenzo Luccioli, Rémy Degenne
-/

/-!
# The debut of a set

The debut after `n` of a set `E ⊆ ι × Ω` is the random time `ω ↦ inf {t ≥ n | (t, ω) ∈ E}`.

## Main definitions

* `MeasureTheory.debut E n`: the debut of `E` after `n`.
* `MeasureTheory.ProgMeasurableSet E 𝓕`: the set `E` is progressively measurable for the
  filtration `𝓕`.

## Main statements

* `MeasureTheory.IsPavingAnalytic.nullMeasurable_debut`: the debut of an analytic set is
  null-measurable with respect to any s-finite measure.
* `MeasureTheory.isStoppingTime_debut`: **debut theorem**. The debut of a progressively measurable
  set is a stopping time, for a filtration that is right-continuous and complete with respect to an
  s-finite measure.
* `MeasureTheory.IsStronglyProgressive.isStoppingTime_hittingAfter`: the hitting time of a
  measurable set by a progressively measurable process is a stopping time, under the same
  assumptions on the filtration.

## Implementation notes

We follow the implementation of hitting times in `Mathlib.Probability.Process.HittingTime`.
The debut has values in `WithTop ι`, ensuring that it is always well-defined.

## References

* [S. He, J. Wang and J. Yan, *Semimartingale theory and stochastic calculus*][he2019semimartingale]
-/


open Filter
open scoped ENNReal NNReal Topology

open MeasureTheory

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}



section Inequalities

variable [ConditionallyCompleteLinearOrder ι] {E : Set (ι × Ω)} {n t : ι} {ω : Ω}

end Inequalities

-- TODO: change the name to reflect the `IsStronglyProgressive` new name

theorem solution
    [ConditionallyCompleteLinearOrder ι]
    [TopologicalSpace ι] [ClosedIciTopology ι] [MeasurableSpace ι] [PolishSpace ι] [BorelSpace ι]
    {P : Measure Ω} [SFinite P]
    {E : Set (ι × Ω)} (hE : MeasurableSet E) (n s : ι) :
    NullMeasurableSet {ω | debut E n ω < s} P := by
  rw [setOf_debut_lt_eq]
  refine MeasurableSet.nullMeasurableSet_snd ?_ P
  exact hE.inter (MeasurableSet.prod measurableSet_Ico .univ)
