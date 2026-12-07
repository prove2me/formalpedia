-- Prove2me | solution 1 for Kyprianou.Ch10.ProgenyClock.finite_upper_observations_approach_finite_upcross
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T04:17:05.856129+00:00
-- url     : https://prove2.me/submissions/d6c84146-31b3-4363-a8d2-bd7c28edd54a

import Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (upcross)
theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (w : Ω) (a τ b : Time)
    (hStart : Y.process 0 w ≤ (a : Mass))
    (hτ : upcross Y a w = (τ : Mass)) (hb : τ < b)
    (hClock : Clock.occupation Y.process w b < ⊤)
    (hMass : ∀ t ∈ Icc τ b, Y.process t w < ⊤) :
    sInf ((fun t : Time => (t : Mass)) '' {t : Time |
      (a : Mass) < Y.process t w ∧ Y.process t w < ⊤ ∧ Clock.occupation Y.process w t < ⊤}) =
      (τ : Mass) := by
  let A := Clock.occupation Y.process w
  let S : Set Time := {t | (a : Mass) < Y.process t w ∧ Y.process t w < ⊤ ∧ A t < ⊤}
  change sInf ((fun t : Time => (t : Mass)) '' S) = (τ : Mass)
  apply le_antisymm
  swap
  · apply le_sInf
    rintro _ ⟨t,ht,rfl⟩
    have hpos : 0 < t := by
      by_contra! h
      have hzero : t = 0 := le_antisymm h bot_le
      exact ht.1.not_ge (hzero.symm ▸ hStart)
    rw [← hτ]
    exact sInf_le ⟨ENNReal.coe_ne_top,ENNReal.coe_pos.mpr hpos,by simpa only [ENNReal.toNNReal_coe] using ht.1⟩
  by_contra! h
  have hc : (τ : Mass) < min (sInf ((fun t : Time => (t : Mass)) '' S)) (b : Mass) :=
    lt_min h (ENNReal.coe_lt_coe.mpr hb)
  have hc' : upcross Y a w < min (sInf ((fun t : Time => (t : Mass)) '' S)) (b : Mass) := hτ.symm ▸ hc
  obtain ⟨z,hz,hlt⟩ := sInf_lt_iff.mp hc'
  have hτz : (τ : Mass) ≤ z := hτ ▸ sInf_le hz
  have hzt : z = (z.toNNReal : Mass) := (ENNReal.coe_toNNReal hz.1).symm
  have hτ' : τ ≤ z.toNNReal := ENNReal.coe_le_coe.mp (hzt ▸ hτz)
  have hb' : z.toNNReal < b := ENNReal.coe_lt_coe.mp (hzt ▸ (lt_min_iff.mp hlt).2)
  have hA : Monotone A := fun _ _ hle =>
    lintegral_mono_set (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr hle))
  have hs : z.toNNReal ∈ S := ⟨hz.2.2,hMass _ ⟨hτ',hb'.le⟩,(hA hb'.le).trans_lt hClock⟩
  have hzInf : sInf ((fun t : Time => (t : Mass)) '' S) ≤ z := by
    rw [hzt]
    exact sInf_le ⟨_,hs,rfl⟩
  exact (lt_min_iff.mp hlt).1.not_ge hzInf

