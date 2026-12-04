-- Prove2me | solution 1 for locallyFinitePositiveMaximumContactsHavePositiveClockAtomsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T00:03:10.194151+00:00
-- url     : https://prove2.me/submissions/4c8efb60-2688-44ae-b9f6-f76ad104879b

import Theorems.hex_e6.hex_54.Thm_strictClockPrelevelDetectsOpenMaximumContactsV1
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

open Set Filter MeasureTheory Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- An isolated positive maximum contact carries a strictly positive
clock atom. This follows directly from support and does not require a
particular enumeration of the exponential marks. -/
private theorem isolatedPositiveMaximumContactHasPositiveClockAtomV1
    {Ω : Type} (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal) (w : Ω)
    (t a b : NNReal) (hta : a < t) (htb : t < b)
    (hContact : X t w = runningMaximum X t w)
    (hm : Monotone (fun u => L u w)) (hSupp : HasLocalTimeSupportAtMaximum X L w)
    (hA : ∀ u : NNReal, a < u → u < t → X u w ≠ runningMaximum X u w)
    (hB : ∀ u : NNReal, t < u → u < b → X u w ≠ runningMaximum X u w) :
    sSup ((fun u => L u w) '' Iio t) < L t w := by
  have ht : 0 < t := (show 0 ≤ a from zero_le).trans_lt hta
  have hb : 0 < b := ht.trans htb
  obtain ⟨_,ha⟩ := strictClockPrelevelDetectsOpenMaximumContactsV1 X L w t ht hm hSupp
  obtain ⟨_,hc⟩ := strictClockPrelevelDetectsOpenMaximumContactsV1 X L w b hb hm hSupp
  have e1 : sSup ((fun u => L u w) '' Iio t) = L a w := by
    apply le_antisymm
    · apply le_of_not_gt
      intro hh
      obtain ⟨u,hu,hut,hue⟩ := (ha a hta).mp hh
      exact hA u hu hut hue
    · exact le_csSup ⟨L t w,by rintro _ ⟨u,hu,rfl⟩; exact hm hu.le⟩ ⟨a,hta,rfl⟩
  have e2 : sSup ((fun u => L u w) '' Iio b) = L t w := by
    apply le_antisymm
    · apply le_of_not_gt
      intro hh
      obtain ⟨u,hu,hut,hue⟩ := (hc t htb).mp hh
      exact hB u hu hut hue
    · exact le_csSup ⟨L b w,by rintro _ ⟨u,hu,rfl⟩; exact hm hu.le⟩ ⟨t,htb,rfl⟩
  rw [e1,← e2]
  exact (hc a (hta.trans htb)).mpr ⟨t,hta,htb,hContact⟩

theorem solution
    {Ω : Type} (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal) (w : Ω)
    (hm : Monotone (fun u => L u w)) (hSupp : HasLocalTimeSupportAtMaximum X L w)
    (hF : ∀ t : NNReal, {u : NNReal | 0 < u ∧ u ≤ t ∧ X u w = runningMaximum X u w}.Finite) :
    ∀ t : NNReal, 0 < t → X t w = runningMaximum X t w →
      sSup ((fun u => L u w) '' Iio t) < L t w := by
  intro t ht hC
  let E : Set NNReal := {u : NNReal | 0 < u ∧ u ≤ t+1 ∧ X u w = runningMaximum X u w} \ {t}
  have hFin : E.Finite := (hF (t+1)).subset (fun _ h => h.1)
  have htE : t ∈ Eᶜ := by simp [E]
  have hN : Eᶜ ∈ 𝓝 t := hFin.isClosed.isOpen_compl.mem_nhds htE
  have hI : Eᶜ ∩ Ioo (0:NNReal) (t+1) ∈ 𝓝 t :=
    inter_mem hN (Ioo_mem_nhds ht (lt_add_of_pos_right _ zero_lt_one))
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hI
  obtain ⟨a,ha,hAt⟩ : ∃ a : NNReal, a ∈ Metric.ball t ε ∧ a < t := by
    let δ : NNReal := (min (t:ℝ) ε / 2).toNNReal
    have hδ : 0 < (δ:ℝ) := by
      rw [Real.coe_toNNReal _ (by positivity)]
      exact div_pos (lt_min (by exact_mod_cast ht) hε) (by norm_num)
    have hδt : (δ:ℝ) ≤ (t:ℝ) := by
      rw [Real.coe_toNNReal _ (by positivity)]
      have hh : min (t:ℝ) ε ≤ (t:ℝ) := min_le_left _ _
      linarith
    have hδε : (δ:ℝ) < ε := by
      rw [Real.coe_toNNReal _ (by positivity)]
      have hh : min (t:ℝ) ε ≤ ε := min_le_right _ _
      linarith
    refine ⟨t-δ,?_,?_⟩
    · change |((t-δ:NNReal):ℝ)-(t:ℝ)| < ε
      rw [NNReal.coe_sub (by exact_mod_cast hδt)]
      have hh : (t:ℝ)-(δ:ℝ)-(t:ℝ) = -(δ:ℝ) := by ring
      rwa [hh,abs_neg,abs_of_nonneg hδ.le]
    · have hlt : ((t-δ:NNReal):ℝ) < (t:ℝ) := by
        rw [NNReal.coe_sub (by exact_mod_cast hδt)]
        linarith
      exact_mod_cast hlt
  obtain ⟨b,hb,htB⟩ : ∃ b : NNReal, b ∈ Metric.ball t ε ∧ t < b := by
    let δ : NNReal := (ε/2).toNNReal
    have hδ : (δ:ℝ) = ε/2 := Real.coe_toNNReal _ (by positivity)
    refine ⟨t+δ,?_,?_⟩
    · change |((t+δ:NNReal):ℝ)-(t:ℝ)| < ε
      rw [NNReal.coe_add,hδ,show (t:ℝ)+ε/2-(t:ℝ)=ε/2 by ring,abs_of_nonneg (by positivity)]
      linarith
    · have hp : 0 < δ := by exact_mod_cast (show 0 < (δ:ℝ) by rw [hδ]; positivity)
      exact lt_add_of_pos_right _ hp
  apply isolatedPositiveMaximumContactHasPositiveClockAtomV1 X L w t a b hAt htB hC hm hSupp
  · intro u hau hut huC
    have huB : u ∈ Metric.ball t ε := by
      have ha' : |(a:ℝ)-(t:ℝ)| < ε := ha
      change |(u:ℝ)-(t:ℝ)| < ε
      have hlt : (u:ℝ) < (t:ℝ) := by exact_mod_cast hut
      have hle : (a:ℝ) ≤ (u:ℝ) := by exact_mod_cast hau.le
      rw [abs_of_neg (sub_neg.mpr hlt)]
      exact (by linarith [neg_le_abs ((a:ℝ)-(t:ℝ))])
    exact (hsub huB).1 ⟨⟨(hsub huB).2.1,(hsub huB).2.2.le,huC⟩,ne_of_lt hut⟩
  · intro u htu hub huC
    have huB : u ∈ Metric.ball t ε := by
      have hb' : |(b:ℝ)-(t:ℝ)| < ε := hb
      change |(u:ℝ)-(t:ℝ)| < ε
      have hlt : (t:ℝ) < (u:ℝ) := by exact_mod_cast htu
      have hle : (u:ℝ) ≤ (b:ℝ) := by exact_mod_cast hub.le
      rw [abs_of_nonneg (sub_nonneg.mpr hlt.le)]
      exact (by linarith [le_abs_self ((b:ℝ)-(t:ℝ))])
    exact (hsub huB).1 ⟨⟨(hsub huB).2.1,(hsub huB).2.2.le,huC⟩,ne_of_gt htu⟩
