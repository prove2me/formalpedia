-- Prove2me | solution 1 for ChoresWMMS.claim_6_expensive_prefix
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:32:08.374636+00:00
-- url     : https://prove2.me/submissions/bf4919d6-4e30-4871-91e4-3bcac5dc9f00

import Theorems.hex_1c.hex_08.Thm_ChoresWMMS_d_le_L
import Theorems.hex_50.hex_16.Thm_ChoresWMMS_proxy_cost_values

namespace ChoresWMMS
namespace C6P

open Finset

variable {n m : ℕ}

theorem expensive_prefix [NeZero n] (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I)
    (a : Fin n) (u : ℝ) (e : Fin m) (he : e.val + 1 ≤ lastAbove I a u) : u < I.v a e := by
  have hne : (univ.filter fun e : Fin m => u < I.v a e).Nonempty := by
    by_contra hc
    rw [not_nonempty_iff_eq_empty] at hc
    unfold lastAbove at he
    rw [hc, sup_empty] at he
    simp at he
  obtain ⟨e', he', hsup⟩ := exists_mem_eq_sup _ hne (fun e : Fin m => e.val + 1)
  rw [mem_filter] at he'
  unfold lastAbove at he
  rw [hsup] at he
  have hle : e ≤ e' := by rw [Fin.le_iff_val_le_val]; omega
  exact lt_of_lt_of_le he'.2 (hI.2.2.2.2.2.2.1 a hle)

theorem lastAbove_le (I : Instance (Fin n) (Fin m)) (a : Fin n) (u : ℝ) :
    lastAbove I a u ≤ m := by
  unfold lastAbove
  apply Finset.sup_le
  intro e _
  omega

theorem card_itemInterval (d : ℕ) (hd : d ≤ m) :
    (itemInterval (m := m) 1 d).card = d := by
  have : (itemInterval (m := m) 1 d).card = (Icc 1 d).card := by
    apply Finset.card_bij (fun e _ => e.val + 1)
    · intro e he
      unfold itemInterval at he
      rw [mem_filter] at he
      rw [mem_Icc]; omega
    · intro e₁ _ e₂ _ h
      exact Fin.ext (by omega)
    · intro b hb
      rw [mem_Icc] at hb
      refine ⟨⟨b - 1, by omega⟩, ?_, by simp; omega⟩
      unfold itemInterval
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      simp only
      omega
  rw [this, Nat.card_Icc]; omega

end C6P
end ChoresWMMS

open ChoresWMMS ChoresWMMS.C6P Finset in
theorem solution {n m : ℕ} [NeZero n] (I : ChoresWMMS.Instance (Fin n) (Fin m))
    (hI : IsCanonical I) (r : ℕ) (hr1 : 1 ≤ r) (hrk : r ≤ numGroups I) (a : Fin n) :
    (∀ e : Fin m, e.val + 1 ≤ lastAbove I a (groupWeight I r) → groupWeight I r < I.v a e) ∧
    (∀ h : ℕ, 1 ≤ h → h ≤ lastAbove I a (groupWeight I r) →
      proxyCost I r h = groupWeight I r) ∧
    proxySum I r 1 (lastAbove I a (groupWeight I r)) ≤
      I.cost a (itemInterval 1 (lastAbove I a (groupWeight I r))) := by
  set d := lastAbove I a (groupWeight I r) with hd
  have h1 : ∀ e : Fin m, e.val + 1 ≤ d → groupWeight I r < I.v a e :=
    fun e he => expensive_prefix I hI a _ e he
  have hdL : (d : ℝ) ≤ threshold I r := (d_le_L I hI r hr1 hrk).1 a
  have h2 : ∀ h : ℕ, 1 ≤ h → h ≤ d → proxyCost I r h = groupWeight I r := by
    intro h _ hh
    have hn : (0 : ℝ) ≤ ∑ s ∈ Icc r r, (groupSize I s : ℝ) := by positivity
    have hh' : (h : ℝ) ≤ d := by exact_mod_cast hh
    exact (proxy_cost_values I r h).1 r le_rfl hrk (by linarith) (Or.inl rfl)
  refine ⟨h1, h2, ?_⟩
  have e1 : proxySum I r 1 d = (d : ℝ) * groupWeight I r := by
    unfold proxySum
    have : ∑ h ∈ Icc 1 d, proxyCost I r h = ∑ _h ∈ Icc 1 d, groupWeight I r :=
      Finset.sum_congr rfl (fun h hh => by rw [mem_Icc] at hh; exact h2 h hh.1 hh.2)
    rw [this, sum_const, Nat.card_Icc, nsmul_eq_mul]
    congr 1
  rw [e1]
  have hcard := card_itemInterval (m := m) d (lastAbove_le I a _)
  unfold Instance.cost
  calc (d : ℝ) * groupWeight I r = ∑ _e ∈ itemInterval (m := m) 1 d, groupWeight I r := by
        rw [sum_const, hcard, nsmul_eq_mul]
    _ ≤ ∑ e ∈ itemInterval 1 d, I.v a e := by
        apply sum_le_sum
        intro e he
        unfold itemInterval at he
        rw [mem_filter] at he
        exact (h1 e he.2.2).le
