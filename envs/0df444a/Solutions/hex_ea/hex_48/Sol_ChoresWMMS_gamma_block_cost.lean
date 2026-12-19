-- Prove2me | solution 1 for ChoresWMMS.gamma_block_cost
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T14:17:09.769659+00:00
-- url     : https://prove2.me/submissions/ff8c0b0c-96ea-4018-ad4d-52913e94b440

import Theorems.hex_2c.hex_7e.Thm_ChoresWMMS_claim_1

namespace ChoresWMMS
namespace GB

open Finset

theorem groupWeight_nonneg {n m : ℕ} (I : Instance (Fin n) (Fin m)) (hv : I.Valid) (q : ℕ) :
    0 ≤ groupWeight I q := by
  unfold groupWeight
  split_ifs with h
  · have hmem := Finset.orderEmbOfFin_mem (weightValues I) rfl
      ⟨numGroups I - q, by have := h.1; have := h.2; simp only [numGroups] at *; omega⟩
    unfold weightValues at hmem
    obtain ⟨a, -, ha⟩ := Finset.mem_image.mp hmem
    unfold weightValues
    rw [← ha]; exact (hv.1 a).le
  · exact le_refl 0

theorem card_interval {m : ℕ} (L c : ℕ) :
    (itemInterval (m := m) (L + 1) (L + c)).card ≤ c := by
  have h : (itemInterval (m := m) (L + 1) (L + c)).card ≤ (Ico L (L + c)).card := by
    apply Finset.card_le_card_of_injOn (fun e : Fin m => e.val)
    · intro e he
      have he' := Finset.mem_coe.1 he
      simp only [itemInterval, mem_filter, mem_univ, true_and] at he'
      simp only [coe_Ico, Set.mem_Ico]; omega
    · intro x _ y _ hxy; exact Fin.ext hxy
  simpa using h

theorem beyond {n m : ℕ} [NeZero n] (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I)
    (a : Fin n) (s : ℕ) (hs1 : 1 ≤ s) (hsk : s ≤ numGroups I) (L : ℕ)
    (hL : threshold I s = L) (S : Finset (Fin m)) (hS : ∀ e ∈ S, L < e.val + 1) :
    I.cost a S ≤ S.card * groupWeight I s := by
  unfold Instance.cost
  have : ∑ e ∈ S, I.v a e ≤ ∑ _e ∈ S, groupWeight I s := by
    apply sum_le_sum
    intro e he
    apply claim_1 I hI a e s hs1 hsk
    rw [hL]; exact_mod_cast hS e he
  simpa [sum_const, nsmul_eq_mul] using this

end GB
end ChoresWMMS

open ChoresWMMS ChoresWMMS.GB Finset in
theorem solution {n m : ℕ} [NeZero n] (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I)
    (a : Fin n) (s : ℕ) (hs1 : 1 ≤ s) (hsk : s ≤ numGroups I) (L : ℕ)
    (hL : threshold I s = L) :
    (∀ S : Finset (Fin m), (∀ e ∈ S, L < e.val + 1) → I.cost a S ≤ S.card * groupWeight I s) ∧
    (itemInterval (m := m) (L + 1) (L + groupSize I s)).card ≤ groupSize I s ∧
    I.cost a (itemInterval (m := m) (L + 1) (L + groupSize I s)) ≤ groupTotal I s := by
  have hc := card_interval (m := m) L (groupSize I s)
  refine ⟨beyond I hI a s hs1 hsk L hL, hc, ?_⟩
  have hb := beyond I hI a s hs1 hsk L hL (itemInterval (m := m) (L + 1) (L + groupSize I s))
    (fun e he => by simp only [itemInterval, mem_filter, mem_univ, true_and] at he; omega)
  have hw := groupWeight_nonneg I hI.1 s
  have hc' : ((itemInterval (m := m) (L + 1) (L + groupSize I s)).card : ℝ) ≤ groupSize I s := by
    exact_mod_cast hc
  unfold groupTotal
  nlinarith
