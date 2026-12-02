-- Prove2me | solution 1 for SilverRateLB.lemma_3_5
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:54:58.515157+00:00
-- url     : https://prove2.me/submissions/48d1de00-debf-4e81-93f6-c509bdb2b6f8
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_4c.hex_54.Def_SilverRateLB_V
import Definitions.hex_af.hex_4c.Def_SilverRateLB_pSil
import Definitions.hex_80.hex_09.Def_SilverRateLB_aOf
import Theorems.hex_86.hex_cb.Thm_SilverRateLB_lemma_B_2
import Theorems.hex_75.hex_8c.Thm_SilverRateLB_lemma_3_3
import Theorems.hex_c8.hex_db.Thm_SilverRateLB_lemma_3_4

section
namespace SilverRateLB.Dev.Common
open SilverRateLB

lemma hAt_nonneg {H : List ℝ} (hH : ∀ h ∈ H, 0 ≤ h) (t : ℕ) : 0 ≤ hAt H t := by
  unfold hAt
  by_cases h : t - 1 < H.length
  · rw [List.getD_eq_getElem _ _ h]; exact hH _ (List.getElem_mem h)
  · rw [List.getD_eq_default _ _ (by omega)]

lemma gapMass_nonneg {H : List ℝ} (hH : ∀ h ∈ H, 0 ≤ h) (T : Finset ℕ) (i : ℕ) :
    0 ≤ gapMass H T i :=
  Finset.sum_nonneg fun t _ => hAt_nonneg hH t

lemma tIdx_mem (H : List ℝ) (T : Finset ℕ) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ T.card) :
    tIdx H T i ∈ T := by
  unfold tIdx
  rw [if_neg (by omega)]
  have : i - 1 < (T.sort (· ≤ ·)).length := by simp [Finset.length_sort]; omega
  rw [List.getD_eq_getElem _ _ this]
  exact (Finset.mem_sort _).mp (List.getElem_mem this)

lemma ckptStep_gt {H : List ℝ} {T : Finset ℕ} (hT : IsAdmissible H T) {i : ℕ} (h1 : 1 ≤ i)
    (h2 : i ≤ T.card) : 2 < ckptStep H T i :=
  (hT _ (tIdx_mem H T h1 h2)).2.2

lemma ckptCost_nonneg {a c Λ : ℝ} (hc : 0 < c) (ha : 0 ≤ a) (hΛ : 0 ≤ Λ) {H : List ℝ}
    (hH : ∀ h ∈ H, 0 ≤ h) {T : Finset ℕ} (hT : IsAdmissible H T) : 0 ≤ ckptCost a c Λ H T := by
  unfold ckptCost
  refine mul_nonneg (mul_nonneg hc.le (add_nonneg hΛ (gapMass_nonneg hH _ _)))
    (Finset.prod_nonneg fun i hi => ?_)
  rw [Finset.mem_Icc] at hi
  exact div_nonneg (mul_nonneg hc.le (add_nonneg ha (gapMass_nonneg hH _ _)))
    (sub_nonneg.2 (ckptStep_gt hT hi.1 hi.2).le)

lemma exists_tight (a c Λ : ℝ) (H : List ℝ) :
    ∃ T, IsAdmissible H T ∧ ckptCost a c Λ H T = V a c Λ H := by
  classical
  obtain ⟨T, hT, h⟩ := Finset.exists_mem_eq_inf' (s := admissibleSets H)
    ⟨∅, by simp [admissibleSets, IsAdmissible]⟩ (ckptCost a c Λ H)
  refine ⟨T, ?_, h.symm⟩
  simp only [admissibleSets, Finset.mem_filter] at hT
  exact hT.2

lemma V_nonneg {a c Λ : ℝ} (hc : 0 < c) (ha : 0 ≤ a) (hΛ : 0 ≤ Λ) {H : List ℝ}
    (hH : ∀ h ∈ H, 0 ≤ h) : 0 ≤ V a c Λ H := by
  obtain ⟨T, hT, h⟩ := exists_tight a c Λ H
  rw [← h]; exact ckptCost_nonneg hc ha hΛ hH hT

lemma one_le_pSil : 1 ≤ pSil := by
  unfold pSil
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]
  have : (1 : ℝ) ≤ Real.sqrt 2 := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 2 by norm_num)
    simpa using this
  linarith

end SilverRateLB.Dev.Common
end

section
namespace SilverRateLB.Dev.Sums
open SilverRateLB

lemma sum_take_getD (l : List ℝ) (m : ℕ) :
    (l.take m).sum = ∑ k ∈ Finset.range m, l.getD k 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih]
    by_cases h : m < l.length
    · rw [List.sum_take_succ _ _ h, List.getD_eq_getElem _ _ h]
    · have h' : l.length ≤ m := by omega
      rw [List.take_of_length_le h', List.take_of_length_le (by omega),
        List.getD_eq_default _ _ h']; simp

lemma gap_sum (H : List ℝ) (lo hi : ℕ) :
    ∑ s ∈ Finset.Ioo lo hi, hAt H s = ((H.drop lo).take (hi - lo - 1)).sum := by
  rw [sum_take_getD, ← Finset.Ico_add_one_left_eq_Ioo, Finset.sum_Ico_eq_sum_range]
  apply Finset.sum_congr (by congr 1)
  intro k _
  unfold hAt
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
  congr 2
  omega

lemma ckptCost_empty (a c μ : ℝ) (H : List ℝ) : ckptCost a c μ H ∅ = c * (μ + H.sum) := by
  unfold ckptCost gapMass
  have : tIdx H ∅ 1 = H.length + 1 := by simp [tIdx]
  have h0 : tIdx H ∅ 0 = 0 := by simp [tIdx]
  simp only [Finset.card_empty, zero_add, Finset.Icc_self, Finset.prod_empty, mul_one,
    Nat.sub_self, this, h0]
  rw [gap_sum]
  simp

lemma ckptCost_single (a c μ : ℝ) (H : List ℝ) (t : ℕ) (h1 : 1 ≤ t) (h2 : t ≤ H.length) :
    ckptCost a c μ H {t} =
      c * (μ + (H.drop t).sum) * (c * (a + (H.take (t - 1)).sum) / (hAt H t - 2)) := by
  have hT1 : tIdx H {t} 1 = t := by simp [tIdx]
  have hT2 : tIdx H {t} 2 = H.length + 1 := by simp [tIdx]
  have hT0 : tIdx H {t} 0 = 0 := by simp [tIdx]
  unfold ckptCost gapMass ckptStep
  simp only [Finset.card_singleton, show Finset.Icc 1 1 = {1} from rfl, Finset.prod_singleton,
    hT1, hT2, hT0, Nat.add_sub_cancel]
  rw [gap_sum, gap_sum]
  have e1 : (H.drop t).take (H.length + 1 - t - 1) = H.drop t := by
    apply List.take_of_length_le; simp; omega
  rw [e1]
  simp

end SilverRateLB.Dev.Sums
end

section
namespace SilverRateLB.Dev.E35
open SilverRateLB

lemma step (a c p Λ hh SL SR VL VR Vs : ℝ) (u m : ℕ) (ha : 2 ≤ a) (hc1 : 1 < c) (hc2 : c ≤ 2)
    (hp1 : pSil + c - 1 ≤ p) (hp2 : p ≤ 3 / 2) (hΛ : a ≤ Λ) (hSL0 : 0 ≤ SL) (hSR0 : 0 ≤ SR)
    (hh2 : 2 < hh) (hE : Vs = c * (Λ + (SL + hh + SR)))
    (hS : Vs = c * (Λ + SR) * (c * (a + SL) / (hh - 2)))
    (hle : Vs ≤ VL * VR / (hh - 2)) (hVL0 : 0 ≤ VL) (hVR0 : 0 ≤ VR)
    (hVL : VL ≤ c * (a + SL)) (hVR : VR ≤ c * (Λ + SR))
    (ihL : (VL / c) ^ (1 / p) ≤ a ^ (1 / p) * u + a ^ (1 / p))
    (ihR : (VR / c) ^ (1 / p) ≤ a ^ (1 / p) * m + Λ ^ (1 / p)) :
    (Vs / c) ^ (1 / p) ≤ a ^ (1 / p) * ((u + 1 + m : ℕ) : ℝ) + Λ ^ (1 / p) := by
  have hc : 0 < c := by linarith
  have hB : 0 < hh - 2 := by linarith
  have hx : 0 < a + SL := by linarith
  have hy : 0 < Λ + SR := by linarith
  have hWdef : Vs / c = (a + SL) + (Λ + SR) + (hh - 2) - (a - 2) := by
    rw [hE]; field_simp; ring
  have hWB : Vs / c * (hh - 2) = c * (a + SL) * (Λ + SR) := by
    rw [hS]; field_simp
  have hB2 := lemma_B_2 a c p ha hc1 hc2 hp1 hp2 (a + SL) (Λ + SR) (hh - 2) (Vs / c)
    (by linarith) (by linarith) hB hWdef hWB
  have hkey : c * (c * (a + SL) * (Λ + SR)) ≤ VL * VR := by
    have h1 : Vs * (hh - 2) = c * (Λ + SR) * (c * (a + SL)) := by rw [hS]; field_simp
    have h2 : Vs * (hh - 2) ≤ VL * VR := by
      have := (le_div_iff₀ hB).mp hle; exact this
    nlinarith
  have hcy : 0 < c * (Λ + SR) := by positivity
  have hcx : 0 < c * (a + SL) := by positivity
  have hVL' : c * (a + SL) ≤ VL := by
    have h1 : VL * VR ≤ VL * (c * (Λ + SR)) := mul_le_mul_of_nonneg_left hVR hVL0
    have h2 : c * (a + SL) * (c * (Λ + SR)) ≤ VL * (c * (Λ + SR)) := by nlinarith
    exact le_of_mul_le_mul_right h2 hcy
  have hVR' : c * (Λ + SR) ≤ VR := by
    have h1 : VL * VR ≤ c * (a + SL) * VR := mul_le_mul_of_nonneg_right hVL hVR0
    have h2 : c * (Λ + SR) * (c * (a + SL)) ≤ VR * (c * (a + SL)) := by nlinarith
    exact le_of_mul_le_mul_right h2 hcx
  have eL : VL / c = a + SL := by
    rw [div_eq_iff hc.ne']; linarith
  have eR : VR / c = Λ + SR := by
    rw [div_eq_iff hc.ne']; linarith
  rw [eL] at ihL
  rw [eR] at ihR
  push_cast
  linarith
end SilverRateLB.Dev.E35
end

section
namespace SilverRateLB.Dev.E35
open SilverRateLB

lemma V_le_empty (a c μ : ℝ) (H : List ℝ) : V a c μ H ≤ c * (μ + H.sum) := by
  rw [← Sums.ckptCost_empty]
  unfold V
  exact Finset.inf'_le _ (by simp [admissibleSets, IsAdmissible])

lemma V_nil (a c μ : ℝ) : V a c μ [] = c * μ := by
  obtain ⟨T, hT, h⟩ := Common.exists_tight a c μ ([] : List ℝ)
  have : T = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro t ht
    have := (hT t ht).2.1
    simp at this; have := (hT t ht).1; omega
  subst this
  rw [← h, Sums.ckptCost_empty]; simp

theorem chk_lemma_3_5 (a c p : ℝ) (ha : 2 ≤ a) (hc1 : 1 < c) (hc2 : c ≤ 2)
    (hp1 : pSil + c - 1 ≤ p) (hp2 : p ≤ 3 / 2) (n : ℕ) (Λ : ℝ) (hΛ : a ≤ Λ) (H : List ℝ)
    (hlen : H.length = n) (hH : ∀ h ∈ H, 0 ≤ h) :
    (V a c Λ H / c) ^ (1 / p) ≤ a ^ (1 / p) * n + Λ ^ (1 / p) := by
  have hc : 0 < c := by linarith
  have hp0 : 0 < p := by have := Common.one_le_pSil; linarith
  have hν : 0 ≤ 1 / p := by positivity
  induction n using Nat.strong_induction_on generalizing Λ H with
  | _ n ih =>
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : H = [] := List.length_eq_zero_iff.mp hlen
    subst this
    rw [V_nil, mul_div_cancel_left₀ _ hc.ne']
    simp
  · obtain ⟨Hs, hlens, hnns, hmax⟩ :=
      (lemma_3_4 a c Λ hc ha hΛ n hn).2.1
    have htight := (lemma_3_4 a c Λ hc ha hΛ n hn).2.2 Hs hlens hnns hmax
    have hmono : V a c Λ H ≤ V a c Λ Hs := hmax H hlen hH
    have hV0 : 0 ≤ V a c Λ H := Common.V_nonneg hc (by linarith) (by linarith) hH
    suffices hgoal : (V a c Λ Hs / c) ^ (1 / p) ≤ a ^ (1 / p) * n + Λ ^ (1 / p) by
      refine le_trans ?_ hgoal
      apply Real.rpow_le_rpow (by positivity) _ hν
      exact div_le_div_of_nonneg_right hmono hc.le
    obtain ⟨hemp, t, ht⟩ := htight
    have hEmpty : V a c Λ Hs = c * (Λ + Hs.sum) := by
      rw [← Sums.ckptCost_empty]; exact hemp.2.symm
    obtain ⟨hadm, hcost⟩ := ht
    obtain ⟨h1t, h2t, h3t⟩ := hadm t (Finset.mem_singleton_self t)
    obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
    have hSingle := Sums.ckptCost_single a c Λ Hs (u + 1) h1t h2t
    rw [hcost] at hSingle
    simp only [Nat.add_sub_cancel] at hSingle
    have hSL0 : 0 ≤ (Hs.take u).sum := List.sum_nonneg fun x hx => hnns x (List.mem_of_mem_take hx)
    have hSR0 : 0 ≤ (Hs.drop (u + 1)).sum :=
      List.sum_nonneg fun x hx => hnns x (List.mem_of_mem_drop hx)
    have hsum : Hs.sum = (Hs.take u).sum + hAt Hs (u + 1) + (Hs.drop (u + 1)).sum := by
      have e1 := List.sum_take_add_sum_drop Hs (u + 1)
      rw [List.sum_take_succ _ _ (by omega)] at e1
      have : hAt Hs (u + 1) = Hs[u] := by
        unfold hAt; simp [List.getElem?_eq_getElem (show u < Hs.length by omega)]
      rw [this]; linarith
    have h33 := lemma_3_3 a c Λ hc ha hΛ Hs hnns (by omega)
    have hmin := le_trans h33.le (min_le_right _ _)
    have hmem : u + 1 ∈ (Finset.Icc 1 Hs.length).filter (fun t => 2 < hAt Hs t) := by
      simp only [Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨h1t, h2t⟩, h3t⟩
    have hle := le_trans hmin (Finset.inf_le hmem)
    simp only [Nat.add_sub_cancel] at hle
    have hle' := WithTop.coe_le_coe.mp hle
    have hVL0 : 0 ≤ V a c a (Hs.take u) := Common.V_nonneg hc (by linarith) (by linarith)
      (fun x hx => hnns x (List.mem_of_mem_take hx))
    have hVR0 : 0 ≤ V a c Λ (Hs.drop (u + 1)) := Common.V_nonneg hc (by linarith) (by linarith)
      (fun x hx => hnns x (List.mem_of_mem_drop hx))
    have hlenL : (Hs.take u).length = u := by simp; omega
    have hlenR : (Hs.drop (u + 1)).length = n - (u + 1) := by simp; omega
    have ihL := ih u (by omega) a le_rfl (Hs.take u) hlenL
      (fun x hx => hnns x (List.mem_of_mem_take hx))
    have ihR := ih (n - (u + 1)) (by omega) Λ hΛ (Hs.drop (u + 1)) hlenR
      (fun x hx => hnns x (List.mem_of_mem_drop hx))
    have hVLle := V_le_empty a c a (Hs.take u)
    have hVRle := V_le_empty a c Λ (Hs.drop (u + 1))
    have hE : V a c Λ Hs = c * (Λ + ((Hs.take u).sum + hAt Hs (u + 1) + (Hs.drop (u + 1)).sum)) := by
      rw [hEmpty, hsum]
    have := step a c p Λ (hAt Hs (u + 1)) (Hs.take u).sum (Hs.drop (u + 1)).sum
      (V a c a (Hs.take u)) (V a c Λ (Hs.drop (u + 1))) (V a c Λ Hs) u (n - (u + 1))
      ha hc1 hc2 hp1 hp2 hΛ hSL0 hSR0 h3t hE hSingle hle' hVL0 hVR0 hVLle hVRle ihL ihR
    have hn' : u + 1 + (n - (u + 1)) = n := by omega
    rw [hn'] at this
    exact this

end SilverRateLB.Dev.E35
end
theorem solution : type_of% @SilverRateLB.Dev.E35.chk_lemma_3_5 := @SilverRateLB.Dev.E35.chk_lemma_3_5
