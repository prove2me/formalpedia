-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.inverse_strictly_before_cutoff_iff_level_below_occupation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T14:47:23.973023+00:00
-- url     : https://prove2.me/submissions/9c0235da-2162-4dea-a23e-af1177cffbab

import Theorems.hex_d7.hex_6b.Thm_Kyprianou_Ch10_LampertiRepair_occupation_strict_level_detected_at_earlier_physical_time
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution
    (Y : Time → Unit → Mass) (u : Mass) (t : Time) :
    Clock.inverse (Clock.occupation Y ()) u < (t : Mass) ↔
      u < Clock.occupation Y () t := by
  constructor
  · intro h
    obtain ⟨z,⟨hz,huz⟩,hzt⟩ := sInf_lt_iff.mp h
    have H : z.toNNReal ≤ t := ENNReal.coe_le_coe.mp (by
      rw [ENNReal.coe_toNNReal hz]
      exact hzt.le)
    exact huz.trans_le (lintegral_mono_set (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr H)))
  · intro h
    obtain ⟨s,hst,hs⟩ := Kyprianou.Ch10.LampertiRepair.occupation_strict_level_detected_at_earlier_physical_time Y () u t h
    have H : Clock.inverse (Clock.occupation Y ()) u ≤ (s : Mass) :=
      sInf_le ⟨ENNReal.coe_ne_top, by simpa only [ENNReal.toNNReal_coe] using hs⟩
    exact H.trans_lt (ENNReal.coe_lt_coe.mpr hst)
