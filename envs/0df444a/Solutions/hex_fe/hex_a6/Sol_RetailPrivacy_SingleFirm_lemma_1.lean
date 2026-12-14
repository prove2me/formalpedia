-- Prove2me | solution 1 for RetailPrivacy.SingleFirm.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:05:52.59386+00:00
-- url     : https://prove2.me/submissions/453d2a8f-c690-4bcd-8697-c48dc4fa9f14

import Mathlib
import Definitions.hex_45.hex_cc.Def_RetailPrivacy_SingleFirm_Model

open RetailPrivacy.SingleFirm

theorem solution (c δ v p s r : ℝ) (hc : 0 < c) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hv : 0 < v)
    (hp : p ≤ v) (hREE : IsREE .R true v c δ p s r) :
    {θ : ℝ | θ ∈ Set.Icc 0 1 ∧ utilDisclose v δ p r θ < utilHide v p θ ∧
        0 ≤ utilHide v p θ} = Set.Ico 0 r ∧
    {θ : ℝ | θ ∈ Set.Icc 0 1 ∧ utilHide v p θ ≤ utilDisclose v δ p r θ ∧
        0 ≤ utilDisclose v δ p r θ} = Set.Icc r (min ((v - p - r * δ) / (1 - δ)) 1) ∧
    {θ : ℝ | θ ∈ Set.Icc 0 1 ∧ buyUtil true v δ p r θ < 0} =
        Set.Ioc (min ((v - p - r * δ) / (1 - δ)) 1) 1 := by
  let t := (v - p - r * δ) / (1 - δ)
  have hden : 0 < 1 - δ := sub_pos.mpr hδ1
  have hcmp (θ : ℝ) : utilHide v p θ ≤ utilDisclose v δ p r θ ↔ r ≤ θ := by
    rw [← mul_le_mul_iff_left₀ hδ0 (b := r) (c := θ)]
    unfold utilHide utilDisclose
    constructor <;> intro h <;> linarith only [h]
  have hcut (θ : ℝ) : 0 ≤ utilDisclose v δ p r θ ↔ θ ≤ t := by
    unfold utilDisclose t
    rw [le_div_iff₀ hden]
    constructor <;> intro h <;> linarith only [h]
  change IsMaxOn (fun x => dataProfit c δ s x) (Set.Ici 0) r ∧
    s = discloseQty v δ p r at hREE
  have hbound : 0 ≤ r ∧ r ≤ min t 1 := by
    by_cases hr : r = 0
    · have ht : 0 ≤ t := by
        simp only [t, hr, zero_mul, sub_zero]
        exact div_nonneg (sub_nonneg.mpr hp) hden.le
      rw [hr]
      exact ⟨le_rfl, le_min ht zero_le_one⟩
    -- At nonzero intensity, comparison with zero forces positive revenue.
    have hcost : c * r ^ 2 ≤ r * δ * s := by
      simpa [dataProfit, sub_nonneg] using
        (isMaxOn_iff.mp hREE.1 0 (Set.mem_Ici.mpr le_rfl))
    have hrev : 0 < r * δ * s := (mul_pos hc (sq_pos_of_ne_zero hr)).trans_le hcost
    have hs : 0 ≤ s := by
      rw [hREE.2]
      exact ENNReal.toReal_nonneg
    constructor
    · by_contra! hneg
      exact hrev.not_ge (mul_nonpos_of_nonpos_of_nonneg
        (mul_neg_of_neg_of_pos hneg hδ0).le hs)
    · have hne : {θ : ℝ | θ ∈ Set.Icc 0 1 ∧
          utilHide v p θ ≤ utilDisclose v δ p r θ ∧ 0 ≤ utilDisclose v δ p r θ} ≠ ∅ := by
        intro he
        have hs0 := hREE.2
        rw [discloseQty, he] at hs0
        simp [hs0] at hrev
      obtain ⟨θ, hθ, hcomp, hnonneg⟩ := Set.nonempty_iff_ne_empty.mpr hne
      exact ((hcmp θ).mp hcomp).trans (le_min ((hcut θ).mp hnonneg) hθ.2)
  obtain ⟨hr0, hr⟩ := hbound
  have hrt : r ≤ t := hr.trans (min_le_left _ _)
  have hr1 : r ≤ 1 := hr.trans (min_le_right _ _)
  have hrp : r ≤ v - p := by
    have hrD := (hcut r).mpr hrt
    unfold utilDisclose at hrD
    linarith only [hrD]
  refine ⟨?_, ?_, ?_⟩
  · ext θ
    have hstrict : utilDisclose v δ p r θ < utilHide v p θ ↔ θ < r := by
      rw [← not_le, hcmp, not_le]
    rw [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ico, hstrict]
    exact ⟨fun h => ⟨h.1.1, h.2.1⟩, fun h =>
      ⟨⟨h.1, h.2.le.trans hr1⟩, h.2, sub_nonneg.mpr (h.2.le.trans hrp)⟩⟩
  · ext θ
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, hcmp, hcut, le_min_iff]
    exact ⟨fun h => ⟨h.2.1, h.2.2, h.1.2⟩, fun h =>
      ⟨⟨hr0.trans h.1, h.2.2⟩, h.1, h.2.1⟩⟩
  · ext θ
    have hinactive : buyUtil true v δ p r θ < 0 ↔ t < θ := by
      change max (utilHide v p θ) (utilDisclose v δ p r θ) < 0 ↔ t < θ
      have hneg : utilDisclose v δ p r θ < 0 ↔ t < θ := by
        rw [← not_le, hcut, not_le]
      rw [max_lt_iff, hneg]
      refine ⟨And.right, fun htθ => ⟨?_, htθ⟩⟩
      exact lt_of_le_of_lt ((hcmp θ).mpr (hrt.trans htθ.le)) (hneg.mpr htθ)
    rw [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ioc, hinactive]
    constructor
    · exact fun h => ⟨lt_of_le_of_lt (min_le_left _ _) h.2, h.1.2⟩
    · rintro ⟨hlt, hle⟩
      have htθ : t < θ := (min_lt_iff.mp hlt).resolve_right (not_lt.mpr hle)
      exact ⟨⟨(hr0.trans hrt).trans htθ.le, hle⟩, htθ⟩
