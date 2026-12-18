-- Prove2me | solution 1 for OracleDistill.lemma_30
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:55:21.448098+00:00
-- url     : https://prove2.me/submissions/c31c9e63-7b23-4f90-b613-a7902fc4db7e

import Mathlib
import Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy
import Definitions.hex_2e.hex_3e.Def_OracleDistill_Constructions
import Theorems.hex_7e.hex_0d.Thm_OracleDistill_lemma_4

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

open OracleDistill
attribute [local instance] Classical.propDecidable

namespace L30

def supp {n : ℕ} (c : Bits n) : Finset (Fin n) := Finset.univ.filter fun i => c i = true

lemma weight_eq {n : ℕ} (c : Bits n) : weight c = (supp c).card := rfl

lemma dotB_eq {n : ℕ} (a z : Bits n) : dotB a z = (supp a ∩ supp z).card := by
  unfold dotB supp
  congr 1
  ext i
  simp

lemma supp_bij {n : ℕ} (k : ℕ) (f : Finset (Fin n) → ℝ) :
    ∑ c ∈ (Finset.univ.filter fun c : Bits n => weight c = k), f (supp c) =
      ∑ T ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), f T := by
  apply Finset.sum_nbij' (fun c => supp c) (fun T i => decide (i ∈ T))
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    simp [Finset.mem_powersetCard, ← weight_eq, hc]
  · intro T hT
    have hT' := Finset.mem_powersetCard.mp hT
    have hf : supp (fun i => decide (i ∈ T)) = T := by ext i; simp [supp]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [weight_eq, hf]; exact hT'.2
  · intro c _; funext i; simp [supp]
  · intro T _; ext i; simp [supp]
  · intro c _; rfl

lemma count_inter {n : ℕ} (S : Finset (Fin n)) (k j : ℕ) (hj : j ≤ k) :
    ((Finset.powersetCard k (Finset.univ : Finset (Fin n))).filter
      fun T => (T ∩ S).card = j).card = S.card.choose j * (n - S.card).choose (k - j) := by
  have hSc : (Sᶜ).card = n - S.card := by rw [Finset.card_compl, Fintype.card_fin]
  rw [← hSc, ← Finset.card_powersetCard j S, ← Finset.card_powersetCard (k - j) Sᶜ,
    ← Finset.card_product]
  symm
  apply Finset.card_nbij' (fun AB => AB.1 ∪ AB.2) (fun T => (T ∩ S, T \ S))
  · intro AB hAB
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_powersetCard] at hAB
    obtain ⟨⟨hA1, hA2⟩, ⟨hB1, hB2⟩⟩ := hAB
    have hdisj : Disjoint AB.1 AB.2 := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have := hB1 hx2
      rw [Finset.mem_compl] at this
      exact this (hA1 hx1)
    have hBS : AB.2 ∩ S = ∅ := by
      ext x; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
      intro hx hxS; have := hB1 hx; rw [Finset.mem_compl] at this; exact this hxS
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · rw [Finset.card_union_of_disjoint hdisj, hA2, hB2]; omega
    · rw [Finset.union_inter_distrib_right, hBS, Finset.union_empty,
        Finset.inter_eq_left.mpr hA1, hA2]
  · intro T hT
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hT
    obtain ⟨⟨-, hTk⟩, hTj⟩ := hT
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_powersetCard]
    refine ⟨⟨Finset.inter_subset_right, hTj⟩, ⟨?_, ?_⟩⟩
    · intro x hx; rw [Finset.mem_sdiff] at hx; exact Finset.mem_compl.mpr hx.2
    · have := Finset.card_sdiff_add_card_inter T S
      omega
  · intro AB hAB
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_powersetCard] at hAB
    obtain ⟨⟨hA1, -⟩, ⟨hB1, -⟩⟩ := hAB
    ext x
    · simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hx | hx, hxS⟩
        · exact hx
        · have := hB1 hx; rw [Finset.mem_compl] at this; exact absurd hxS this
      · intro hx; exact ⟨Or.inl hx, hA1 hx⟩
    · simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hx | hx, hxS⟩
        · exact absurd (hA1 hx) hxS
        · exact hx
      · intro hx
        have := hB1 hx; rw [Finset.mem_compl] at this
        exact ⟨Or.inr hx, this⟩
  · intro T _
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto

lemma kraw_eq {n : ℕ} (k : ℕ) (z : Bits n) :
    ∑ c ∈ (Finset.univ.filter fun c : Bits n => weight c = k), (-1 : ℝ) ^ dotB c z =
      kraw n k (weight z) := by
  simp_rw [dotB_eq]
  rw [supp_bij k (fun T => (-1 : ℝ) ^ (T ∩ supp z).card)]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun T => (T ∩ supp z).card) (t := Finset.range (k + 1))]
  · unfold kraw
    apply Finset.sum_congr rfl
    intro j hj
    have hjk : j ≤ k := by simp at hj; omega
    rw [Finset.sum_congr rfl (fun T hT => by rw [(Finset.mem_filter.mp hT).2]),
      Finset.sum_const, nsmul_eq_mul, count_inter (supp z) k j hjk, ← weight_eq]
    push_cast
    ring
  · intro T hT
    have := Finset.card_le_card (Finset.inter_subset_left (s₁ := T) (s₂ := supp z))
    rw [(Finset.mem_powersetCard.mp hT).2] at this
    simp only [Finset.mem_range]; omega

lemma chi_prod {n : ℕ} (a z : Bits n) :
    (-1 : ℝ) ^ dotB a z = ∏ i, (if (a i && z i) = true then (-1 : ℝ) else 1) := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rfl

lemma chi_xor {n : ℕ} (a b z : Bits n) :
    (-1 : ℝ) ^ dotB a z * (-1 : ℝ) ^ dotB b z = (-1 : ℝ) ^ dotB (xorB a b) z := by
  rw [chi_prod, chi_prod, chi_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  unfold xorB
  cases a i <;> cases b i <;> cases z i <;> simp

lemma xor_self_eq {n : ℕ} (a b : Bits n) : xorB a b = (fun _ => false) ↔ a = b := by
  constructor
  · intro h; funext i; have := congrFun h i; unfold xorB at this
    cases ha : a i <;> cases hb : b i <;> simp_all
  · intro h; subst h; funext i; unfold xorB; simp

lemma weight_zero_iff {n : ℕ} (c : Bits n) : weight c = 0 ↔ c = fun _ => false := by
  unfold weight
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h; funext i; have := h (Finset.mem_univ i); simpa using this
  · intro h i _; rw [h]; simp

lemma weight_le {n : ℕ} (c : Bits n) : weight c ≤ n := by
  unfold weight
  have := Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => c i = true)
  rwa [Finset.card_univ, Fintype.card_fin] at this

lemma card_weight {n : ℕ} (j : ℕ) :
    (Finset.univ.filter fun a : Bits n => weight a = j).card = n.choose j := by
  have := supp_bij (n := n) j (fun _ => 1)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin] at this
  exact_mod_cast this


lemma chi_sum {n : ℕ} (d : Bits n) :
    ∑ z : Bits n, (-1 : ℝ) ^ dotB d z = if d = (fun _ => false) then (2 : ℝ) ^ n else 0 := by
  simp_rw [chi_prod]
  have := (Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset Bool))
    (fun i b => if (d i && b) = true then (-1 : ℝ) else 1)).symm
  rw [Fintype.piFinset_univ] at this
  rw [this]
  have e : ∀ i, ∑ b ∈ (Finset.univ : Finset Bool), (if (d i && b) = true then (-1 : ℝ) else 1) =
      if d i = true then 0 else 2 := by
    intro i; cases d i <;> simp <;> norm_num
  simp_rw [e]
  split_ifs with hd
  · subst hd; simp
  · obtain ⟨i, hi⟩ : ∃ i, d i = true := by
      by_contra hc; push_neg at hc; apply hd; funext i; simpa using hc i
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]

lemma sum_weight {n : ℕ} (f : ℕ → ℝ) :
    ∑ w ∈ Finset.range (n + 1), (n.choose w : ℝ) * f w = ∑ z : Bits n, f (weight z) := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (n + 1))
    (g := fun z : Bits n => weight z) (fun z _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (weight_le z)))]
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.sum_congr rfl (fun z hz => by rw [(Finset.mem_filter.mp hz).2]), Finset.sum_const,
    nsmul_eq_mul, card_weight]

lemma kraw_sq_sum {n : ℕ} (k : ℕ) :
    ∑ w ∈ Finset.range (n + 1), (n.choose w : ℝ) * kraw n k w ^ 2 = 2 ^ n * n.choose k := by
  rw [sum_weight (fun w => kraw n k w ^ 2)]
  simp_rw [← kraw_eq, sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  have e : ∀ c ∈ (Finset.univ.filter fun c : Bits n => weight c = k),
      ∑ c' ∈ (Finset.univ.filter fun c : Bits n => weight c = k), ∑ z : Bits n,
        (-1 : ℝ) ^ dotB c z * (-1 : ℝ) ^ dotB c' z = 2 ^ n := by
    intro c hc
    simp_rw [chi_xor, chi_sum, xor_self_eq]
    rw [Finset.sum_ite_eq]
    rw [if_pos hc]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ.filter fun c : Bits n => weight c = k)]
  rw [Finset.sum_congr rfl e, Finset.sum_const, card_weight, nsmul_eq_mul]
  ring

lemma orth {n : ℕ} (k : ℕ) (hk : k ≤ n) :
    ∑ w ∈ Finset.range (n + 1), piBin n w * Rk n k w ^ 2 = 1 := by
  have hc : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
  have e : ∀ w, piBin n w * Rk n k w ^ 2 = ((n.choose w : ℝ) * kraw n k w ^ 2) / (2 ^ n * n.choose k) := by
    intro w
    unfold piBin Rk
    rw [div_pow, Real.sq_sqrt hc.le]
    field_simp
  simp_rw [e]
  rw [← Finset.sum_div, kraw_sq_sum, div_self (by positivity)]

lemma Rk_big {n : ℕ} (k w : ℕ) (hk : n < k) : Rk n k w = 0 := by
  unfold Rk
  rw [Nat.choose_eq_zero_of_lt hk]
  simp

lemma kraw_zero {n : ℕ} (k : ℕ) : kraw n k 0 = n.choose k := by
  unfold kraw
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj; rw [Nat.choose_eq_zero_of_lt (by omega : 0 < j)]; simp
  · intro h; simp at h

lemma ZW_le {n : ℕ} (β : ℝ) : 0 ≤ ZW n β ∧ ZW n β ≤ 1 := by
  unfold ZW
  constructor
  · apply Finset.sum_nonneg; intro w _; split_ifs
    · unfold piBin; positivity
    · exact le_rfl
  · calc ∑ w ∈ Finset.range (n + 1), (if InWindow n β w then piBin n w else 0)
        ≤ ∑ w ∈ Finset.range (n + 1), piBin n w := by
          apply Finset.sum_le_sum; intro w _; split_ifs
          · exact le_rfl
          · unfold piBin; positivity
      _ = 1 := by
          unfold piBin
          rw [← Finset.sum_div]
          have : (∑ w ∈ Finset.range (n + 1), (n.choose w : ℝ)) = 2 ^ n := by
            exact_mod_cast Nat.sum_range_choose n
          rw [this, div_self (by positivity)]

/-- The binomial mass outside the window. -/
lemma tail_mass (n : ℕ) (hn : 1 ≤ n) (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1 / 2) :
    ∑ w ∈ Finset.range (n + 1), (if InWindow n β w then 0 else piBin n w) ≤
      2 * (2 : ℝ) ^ (-((n : ℝ) * Ibeta β)) := by
  set lam := 1 / 2 - β with hlam
  have hl0 : 0 < lam := by rw [hlam]; linarith
  have hl1 : lam ≤ 1 / 2 := by rw [hlam]; linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hM := (lemma_4 n hn).2.1 lam hl0 hl1 (Nat.floor (lam * n)) (Nat.floor_le (by positivity))
  -- the lower tail
  have hlow : ∑ w ∈ Finset.range (n + 1), (if (w : ℝ) ≤ lam * n then (n.choose w : ℝ) else 0) ≤
      (Mr n (Nat.floor (lam * n)) : ℝ) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    unfold Mr; push_cast
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_range] at hw ⊢
      have := Nat.le_floor hw.2
      omega
    · intro w _ _; positivity
  have hup : ∑ w ∈ Finset.range (n + 1), (if (n : ℝ) - w ≤ lam * n then (n.choose w : ℝ) else 0) =
      ∑ w ∈ Finset.range (n + 1), (if (w : ℝ) ≤ lam * n then (n.choose w : ℝ) else 0) := by
    rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro w hw
    have hw' : w ≤ n := by simp at hw; omega
    have e1 : n + 1 - 1 - w = n - w := by omega
    rw [e1, Nat.choose_symm hw']
    have : ((n - w : ℕ) : ℝ) = (n : ℝ) - w := by push_cast [Nat.cast_sub hw']; ring
    rw [this]
    congr 1
    apply propext
    constructor <;> intro h <;> linarith
  have hsplit : ∀ w ∈ Finset.range (n + 1), (if InWindow n β w then 0 else (n.choose w : ℝ)) ≤
      (if (w : ℝ) ≤ lam * n then (n.choose w : ℝ) else 0) +
        (if (n : ℝ) - w ≤ lam * n then (n.choose w : ℝ) else 0) := by
    intro w hw
    have hw' : w ≤ n := by simp at hw; omega
    have hc : (0 : ℝ) ≤ n.choose w := by positivity
    have hi1 : (0 : ℝ) ≤ (if (w : ℝ) ≤ lam * n then (n.choose w : ℝ) else 0) := by
      split_ifs <;> linarith
    have hi2 : (0 : ℝ) ≤ (if (n : ℝ) - w ≤ lam * n then (n.choose w : ℝ) else 0) := by
      split_ifs <;> linarith
    by_cases hW : InWindow n β w
    · rw [if_pos hW]; linarith
    · rw [if_neg hW]
      have hor : (w : ℝ) ≤ lam * n ∨ (n : ℝ) - w ≤ lam * n := by
        unfold InWindow at hW
        push_neg at hW
        by_cases hw0 : 1 ≤ w
        · have := hW hw0 hw'
          rw [le_abs] at this
          rcases this with h | h
          · right; rw [hlam]; linarith
          · left; rw [hlam]; linarith
        · have : w = 0 := by omega
          subst this
          left; simp; positivity
      rcases hor with h | h
      · rw [if_pos h]; linarith
      · rw [if_pos h]; linarith
  have hsum : ∑ w ∈ Finset.range (n + 1), (if InWindow n β w then 0 else (n.choose w : ℝ)) ≤
      2 * (2 : ℝ) ^ ((n : ℝ) * H2 lam) := by
    calc _ ≤ ∑ w ∈ Finset.range (n + 1), ((if (w : ℝ) ≤ lam * n then (n.choose w : ℝ) else 0) +
          (if (n : ℝ) - w ≤ lam * n then (n.choose w : ℝ) else 0)) := Finset.sum_le_sum hsplit
      _ = 2 * ∑ w ∈ Finset.range (n + 1), (if (w : ℝ) ≤ lam * n then (n.choose w : ℝ) else 0) := by
          rw [Finset.sum_add_distrib, hup]; ring
      _ ≤ 2 * (2 : ℝ) ^ ((n : ℝ) * H2 lam) := by linarith
  have e : ∀ w, (if InWindow n β w then 0 else piBin n w) =
      (if InWindow n β w then 0 else (n.choose w : ℝ)) / 2 ^ n := by
    intro w; unfold piBin; split_ifs <;> simp
  simp_rw [e]
  rw [← Finset.sum_div, div_le_iff₀ (by positivity)]
  have h2n : (2 : ℝ) ^ (-((n : ℝ) * Ibeta β)) * 2 ^ n = (2 : ℝ) ^ ((n : ℝ) * H2 lam) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
    congr 1
    unfold Ibeta; rw [hlam]; ring
  nlinarith [h2n]

lemma sqrt_two_rpow (x : ℝ) : Real.sqrt ((2 : ℝ) ^ x) = (2 : ℝ) ^ (x / 2) := by
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← Real.rpow_add (by norm_num)]
  ring_nf

/-- (E21). -/
lemma tail_bound (n : ℕ) (hn : 1 ≤ n) (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1 / 2) (k : ℕ)
    (hk : k ≤ n) : tailSum n β k ^ 2 ≤ 2 * (2 : ℝ) ^ (-((n : ℝ) * Ibeta β)) := by
  unfold tailSum
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (n + 1))
    (fun w => if InWindow n β w then 0 else Real.sqrt (piBin n w))
    (fun w => Real.sqrt (piBin n w) * Rk n k w)
  have hpi : ∀ w, 0 ≤ piBin n w := by intro w; unfold piBin; positivity
  have e1 : ∀ w, (if InWindow n β w then 0 else Real.sqrt (piBin n w)) *
      (Real.sqrt (piBin n w) * Rk n k w) = if InWindow n β w then 0 else piBin n w * Rk n k w := by
    intro w; split_ifs
    · simp
    · rw [← mul_assoc, Real.mul_self_sqrt (hpi w)]
  have e2 : ∀ w, (if InWindow n β w then 0 else Real.sqrt (piBin n w)) ^ 2 =
      if InWindow n β w then 0 else piBin n w := by
    intro w; split_ifs
    · simp
    · rw [Real.sq_sqrt (hpi w)]
  have e3 : ∀ w, (Real.sqrt (piBin n w) * Rk n k w) ^ 2 = piBin n w * Rk n k w ^ 2 := by
    intro w; rw [mul_pow, Real.sq_sqrt (hpi w)]
  simp_rw [e1, e2, e3] at hcs
  rw [orth k hk, mul_one] at hcs
  exact hcs.trans (tail_mass n hn β hβ0 hβ1)

end L30

/-- **Lemma 30** (Bounds on the source vector; arXiv:2609.31596v1, Lemma 30, p. 74). Every tail sum
with `1 ≤ k ≤ n` satisfies `|e_k| ≤ √2 · 2^{−nI(β)/2}` (E21), so the tail vector satisfies
`‖e⃗‖₂ ≤ 2√(αn) 2^{−nI(β)/2}` (E22), and, if `α < 1/4` and `η ≤ 1/2`, the signal vector satisfies
`‖s⃗‖₂ ≤ 2η · 2^{nH(2α)/2}` (E23). (`r = ⌊αn⌋`, `α > 0`, `β ∈ (0, 1/2)`, `n ≥ 1`, `η ≥ 0`.) -/
theorem solution (n : ℕ) (hn : 1 ≤ n) (α β : ℝ) (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1 / 2) :
    (∀ k : ℕ, 1 ≤ k → k ≤ n →
      |tailSum n β k| ≤ Real.sqrt 2 * (2 : ℝ) ^ (-((n : ℝ) * Ibeta β / 2))) ∧
    vnormR (tailVec n (Nat.floor (α * n)) β) ≤
      2 * Real.sqrt (α * n) * (2 : ℝ) ^ (-((n : ℝ) * Ibeta β / 2)) ∧
    (∀ η : ℝ, α < 1 / 4 → 0 ≤ η → η ≤ 1 / 2 →
      vnormR (signalVec n (Nat.floor (α * n)) β η) ≤
        2 * η * (2 : ℝ) ^ ((n : ℝ) * H2 (2 * α) / 2)) := by
  set r := Nat.floor (α * n) with hr
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hrle : (r : ℝ) ≤ α * n := Nat.floor_le (by positivity)
  set B := 2 * (2 : ℝ) ^ (-((n : ℝ) * Ibeta β)) with hB
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hsqB : Real.sqrt B = Real.sqrt 2 * (2 : ℝ) ^ (-((n : ℝ) * Ibeta β / 2)) := by
    rw [hB, Real.sqrt_mul (by norm_num), L30.sqrt_two_rpow, neg_div]
  -- every tail sum is bounded
  have hall : ∀ k : ℕ, tailSum n β k ^ 2 ≤ B := by
    intro k
    by_cases hk : k ≤ n
    · exact L30.tail_bound n hn β hβ0 hβ1 k hk
    · have : tailSum n β k = 0 := by
        unfold tailSum
        apply Finset.sum_eq_zero
        intro w _
        rw [L30.Rk_big k w (by omega)]; simp
      rw [this]; simpa using hB0
  refine ⟨?_, ?_, ?_⟩
  · intro k _ hk
    rw [← Real.sqrt_sq_eq_abs, ← hsqB]
    exact Real.sqrt_le_sqrt (hall k)
  · unfold vnormR
    have h1 : ∑ k : Fin (2 * r + 1), tailVec n r β k ^ 2 ≤
        ∑ k : Fin (2 * r + 1), (if k.val = 0 then 0 else B) := by
      apply Finset.sum_le_sum
      intro k _
      unfold tailVec
      split_ifs
      · simp
      · exact hall k
    have h2 : ∑ k : Fin (2 * r + 1), (if k.val = 0 then (0 : ℝ) else B) = 2 * r * B := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, if_true, Fin.val_succ, Nat.add_one_ne_zero, if_false,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, zero_add]
      push_cast; ring
    have h3 : 2 * (r : ℝ) * B ≤ 4 * (α * n) * (2 : ℝ) ^ (-((n : ℝ) * Ibeta β)) := by
      rw [hB]
      have : (0 : ℝ) ≤ (2 : ℝ) ^ (-((n : ℝ) * Ibeta β)) := by positivity
      nlinarith
    calc Real.sqrt (∑ k : Fin (2 * r + 1), tailVec n r β k ^ 2)
        ≤ Real.sqrt (4 * (α * n) * (2 : ℝ) ^ (-((n : ℝ) * Ibeta β))) :=
          Real.sqrt_le_sqrt (by linarith)
      _ = 2 * Real.sqrt (α * n) * (2 : ℝ) ^ (-((n : ℝ) * Ibeta β / 2)) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), L30.sqrt_two_rpow,
            neg_div]
          have : Real.sqrt 4 = 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          rw [this]
  · intro η hα4 hη0 hη1
    unfold vnormR
    obtain ⟨hZ0, hZ1⟩ := L30.ZW_le (n := n) β
    have hc0 : 0 ≤ η * ZW n β / (1 - η) := by
      apply div_nonneg (mul_nonneg hη0 hZ0); linarith
    have hc1 : η * ZW n β / (1 - η) ≤ 2 * η := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hR : ∀ k : ℕ, Rk n k 0 ^ 2 ≤ (n.choose k : ℝ) := by
      intro k
      by_cases hk : k ≤ n
      · have hc : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
        unfold Rk
        rw [L30.kraw_zero, div_pow, Real.sq_sqrt hc.le, sq, mul_self_div_self]
      · rw [L30.Rk_big k 0 (by omega)]; simp
    have h1 : ∑ k : Fin (2 * r + 1), signalVec n r β η k ^ 2 ≤
        ∑ k : Fin (2 * r + 1), (2 * η) ^ 2 * (n.choose k.val : ℝ) := by
      apply Finset.sum_le_sum
      intro k _
      unfold signalVec
      split_ifs
      · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; positivity
      · rw [mul_pow, neg_sq]
        apply mul_le_mul (pow_le_pow_left₀ hc0 hc1 2) (hR k) (sq_nonneg _) (by positivity)
    have h2 : ∑ k : Fin (2 * r + 1), (2 * η) ^ 2 * (n.choose k.val : ℝ) =
        (2 * η) ^ 2 * (Mr n (2 * r) : ℝ) := by
      rw [← Finset.mul_sum]
      congr 1
      unfold Mr; push_cast
      exact Fin.sum_univ_eq_sum_range (fun k => (n.choose k : ℝ)) (2 * r + 1)
    have h3 : (Mr n (2 * r) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * H2 (2 * α)) :=
      (lemma_4 n hn).2.1 (2 * α) (by linarith) (by linarith) (2 * r) (by push_cast; linarith)
    calc Real.sqrt (∑ k : Fin (2 * r + 1), signalVec n r β η k ^ 2)
        ≤ Real.sqrt ((2 * η) ^ 2 * (2 : ℝ) ^ ((n : ℝ) * H2 (2 * α))) := by
          apply Real.sqrt_le_sqrt
          calc _ ≤ _ := h1
            _ = (2 * η) ^ 2 * (Mr n (2 * r) : ℝ) := h2
            _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 2 * η * (2 : ℝ) ^ ((n : ℝ) * H2 (2 * α) / 2) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), L30.sqrt_two_rpow]

