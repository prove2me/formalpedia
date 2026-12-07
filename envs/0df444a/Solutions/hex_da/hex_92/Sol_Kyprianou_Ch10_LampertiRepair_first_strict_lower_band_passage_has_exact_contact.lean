-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.first_strict_lower_band_passage_has_exact_contact
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T07:27:57.681614+00:00
-- url     : https://prove2.me/submissions/c78f3784-9fbd-4146-9444-301aa8be783b

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false

theorem solution (f : Time → Mass) (a : Mass)
    (hInit : a ≤ f 0)
    (hR : ∀ t, Tendsto f (𝓝[≥] t) (𝓝 (f t)))
    (hL : ∀ t > 0, ∃ l : Mass, Tendsto f (𝓝[<] t) (𝓝 l))
    (hN : ∀ t > 0, ∀ l : Mass, Tendsto f (𝓝[<] t) (𝓝 l) → l ≤ f t)
    (t : Time)
    (hHit : sInf {v : Mass | v ≠ ⊤ ∧ f v.toNNReal < a} = (t : Mass)) :
    f t = a := by
  let S : Set Mass := {v | v ≠ ⊤ ∧ f v.toNNReal < a}
  have hHit' : sInf S = (t : Mass) := hHit
  have hPre (s : Time) (hs : s < t) : a ≤ f s := by
    by_contra! h
    have H : (s : Mass) ∈ S := ⟨ENNReal.coe_ne_top,by simpa only [ENNReal.toNNReal_coe] using h⟩
    exact (ENNReal.coe_lt_coe.mpr hs).not_ge (hHit' ▸ sInf_le H)
  have hopen : ∀ (z : Time), t < z → ∃ s ∈ Ico t z, f s < a := by
    intro z hz
    obtain ⟨v,hv,hlt⟩ := sInf_lt_iff.mp (hHit'.symm ▸ ENNReal.coe_lt_coe.mpr hz)
    have hV : (v.toNNReal : Mass) = v := ENNReal.coe_toNNReal hv.1
    have hMin : (t : Mass) ≤ v := hHit' ▸ sInf_le hv
    exact ⟨v.toNNReal,⟨ENNReal.coe_le_coe.mp (hV.symm ▸ hMin),
      ENNReal.coe_lt_coe.mp (hV.symm ▸ hlt)⟩,hv.2⟩
  have hLe : f t ≤ a := by
    by_contra! h
    have H : {s : Time | a < f s} ∈ 𝓝[≥] t := hR t (Ioi_mem_nhds h)
    obtain ⟨z,hz,hAll⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp H
    obtain ⟨s,hs,hsA⟩ := hopen z hz
    exact (hAll hs).not_ge hsA.le
  refine le_antisymm hLe ?_
  by_cases ht : 0 < t
  · obtain ⟨l,hl⟩ := hL t ht
    have hAl : a ≤ l := by
      by_contra! h
      have H : {s : Time | f s < a} ∈ 𝓝[<] t := hl (Iio_mem_nhds h)
      obtain ⟨r,hr,hAll⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' ht).mp H
      obtain ⟨s,hs,hs'⟩ := exists_between (show r < t from hr)
      exact (hAll ⟨hs,hs'⟩).not_ge (hPre s hs')
    exact hAl.trans (hN t ht l hl)
  · have h0 : t = 0 := le_antisymm (le_of_not_gt ht) zero_le
    exact h0.symm ▸ hInit
