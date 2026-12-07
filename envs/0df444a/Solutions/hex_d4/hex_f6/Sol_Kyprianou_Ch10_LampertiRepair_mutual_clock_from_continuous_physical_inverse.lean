-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.mutual_clock_from_continuous_physical_inverse
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T14:21:41.368032+00:00
-- url     : https://prove2.me/submissions/7523ebef-7f1c-4431-b5be-7a43a68bc298

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.LeftRightNhds

open Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution (A C : Time → Mass) (hFin : ∀ t, A t ≠ ⊤)
    (hRight : ∀ t, ContinuousWithinAt A (Ici t) t) (hC : Monotone C)
    (hRec : ∀ t, C (A t).toNNReal = (t : Mass)) (t : Time) :
    Clock.inverse C (t : Mass) = A t := by
  apply le_antisymm
  · apply le_of_forall_gt_imp_ge_of_dense
    intro b hb
    have H := (hRight t).tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    have hB : ∀ᶠ s in 𝓝[Ioi t] t, A s < b := H.eventually (Iio_mem_nhds hb)
    have hI : ∀ᶠ s in 𝓝[Ioi t] t, t < s := self_mem_nhdsWithin
    haveI : NeBot (𝓝[Ioi t] t) := nhdsGT_neBot_of_exists_gt ⟨t+1,lt_add_one t⟩
    obtain ⟨s,hs,hsB⟩ := (hI.and hB).exists
    have hS : Clock.inverse C (t : Mass) ≤ A s :=
      sInf_le ⟨hFin s,by rw [hRec]; exact ENNReal.coe_lt_coe.mpr hs⟩
    exact hS.trans hsB.le
  · apply le_sInf
    rintro z ⟨hz,hzt⟩
    by_contra! h
    have htZ : z.toNNReal ≤ (A t).toNNReal := ENNReal.toNNReal_mono (hFin t) h.le
    have H := hC htZ
    rw [hRec] at H
    exact hzt.not_ge H
