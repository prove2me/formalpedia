-- Prove2me | solution 1 for OracleDistill.lemma_29
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:13:40.187019+00:00
-- url     : https://prove2.me/submissions/b9c42e25-cd0c-4999-9ded-42975f59e6f8

import Mathlib
import Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy
import Definitions.hex_2e.hex_3e.Def_OracleDistill_Constructions
import Theorems.hex_7e.hex_0d.Thm_OracleDistill_lemma_4
import Theorems.hex_a9.hex_53.Thm_OracleDistill_lemma_33

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

open OracleDistill
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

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

end L30

namespace W42K

open L30

lemma kraw_mul_sum {n : ℕ} (i j : ℕ) :
    ∑ w ∈ Finset.range (n + 1), (n.choose w : ℝ) * (kraw n i w * kraw n j w) =
      if i = j then (2 : ℝ) ^ n * n.choose i else 0 := by
  rw [sum_weight (fun w => kraw n i w * kraw n j w)]
  simp_rw [← kraw_eq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ.filter fun c : Bits n => weight c = j)]
  have e : ∀ c c' : Bits n, ∑ z : Bits n, (-1 : ℝ) ^ dotB c z * (-1 : ℝ) ^ dotB c' z =
      if c = c' then (2 : ℝ) ^ n else 0 := by
    intro c c'
    simp_rw [chi_xor, chi_sum]
    by_cases h : c = c'
    · rw [if_pos ((xor_self_eq c c').mpr h), if_pos h]
    · rw [if_neg (fun h' => h ((xor_self_eq c c').mp h')), if_neg h]
  simp_rw [e]
  simp_rw [Finset.sum_ite_eq]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    rw [Finset.sum_congr rfl (fun c hc => if_pos hc), Finset.sum_const, card_weight, nsmul_eq_mul]
    ring
  · rw [if_neg hij]
    apply Finset.sum_eq_zero
    intro c hc
    rw [if_neg]
    intro hc'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc hc'
    exact hij (hc.symm.trans hc')

lemma orthonormal {n : ℕ} (i j : ℕ) :
    ∑ w ∈ Finset.range (n + 1), piBin n w * Rk n i w * Rk n j w =
      if i = j ∧ i ≤ n then 1 else 0 := by
  by_cases hi : n < i
  · rw [if_neg (by omega)]
    apply Finset.sum_eq_zero; intro w _
    rw [Rk_big i w hi]; ring
  by_cases hj : n < j
  · rw [if_neg (by omega)]
    apply Finset.sum_eq_zero; intro w _
    rw [Rk_big j w hj]; ring
  have hci : (0 : ℝ) < n.choose i := by exact_mod_cast Nat.choose_pos (by omega)
  have hcj : (0 : ℝ) < n.choose j := by exact_mod_cast Nat.choose_pos (by omega)
  have e : ∀ w, piBin n w * Rk n i w * Rk n j w =
      ((n.choose w : ℝ) * (kraw n i w * kraw n j w)) /
        (2 ^ n * (Real.sqrt (n.choose i) * Real.sqrt (n.choose j))) := by
    intro w
    unfold piBin Rk
    field_simp
  simp_rw [e]
  rw [← Finset.sum_div, kraw_mul_sum]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, if_pos ⟨rfl, by omega⟩, Real.mul_self_sqrt hci.le, div_self (by positivity)]
  · rw [if_neg hij, if_neg (fun h => hij h.1), zero_div]

noncomputable def Kpoly (n k : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (k + 1), Polynomial.C ((-1 : ℝ) ^ j / ((j.factorial : ℝ) * ((k - j).factorial : ℝ))) *
    (descPochhammer ℝ j * (descPochhammer ℝ (k - j)).comp (Polynomial.C (n : ℝ) - Polynomial.X))

lemma Kpoly_eval (n k w : ℕ) (hw : w ≤ n) : (Kpoly n k).eval (w : ℝ) = kraw n k w := by
  unfold Kpoly kraw
  rw [Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl; intro j hj
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_comp,
    descPochhammer_eval_eq_descFactorial, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
  rw [show ((n : ℝ) - w) = ((n - w : ℕ) : ℝ) by push_cast [Nat.cast_sub hw]; ring,
    descPochhammer_eval_eq_descFactorial]
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  have h1 : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have h2 : ((k - j).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k - j)
  field_simp

lemma Kpoly_natDegree (n k : ℕ) : (Kpoly n k).natDegree ≤ k := by
  unfold Kpoly
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_mul_le).trans ?_
  have h1 : (descPochhammer ℝ j).natDegree = j := descPochhammer_natDegree ℝ j
  have h2 : ((descPochhammer ℝ (k - j)).comp (Polynomial.C (n : ℝ) - Polynomial.X)).natDegree ≤
      k - j := by
    refine (Polynomial.natDegree_comp_le).trans ?_
    rw [descPochhammer_natDegree]
    have : (Polynomial.C (n : ℝ) - Polynomial.X).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_sub_le _ _).trans ?_; simp
    calc (k - j) * (Polynomial.C (n : ℝ) - Polynomial.X).natDegree ≤ (k - j) * 1 :=
          Nat.mul_le_mul_left _ this
      _ = k - j := mul_one _
  simp only [Finset.mem_range] at hj
  omega

end W42K

namespace W42J

open L30 W42K

variable {n r : ℕ}

noncomputable def uF (n r : ℕ) (c : Fin (2 * r + 1) → ℝ) (w : ℕ) : ℝ := ∑ j, c j * Rk n j w

lemma quad_H (n r : ℕ) (β : ℝ) (c : Fin (2 * r + 1) → ℝ) :
    c ⬝ᵥ (Hmat n r β *ᵥ c) = ∑ w ∈ Finset.range (n + 1),
      if InWindow n β w then piBin n w * uF n r c w ^ 2 else 0 := by
  unfold Hmat uF
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  have e : ∀ w, (if InWindow n β w then piBin n w * (∑ j : Fin (2 * r + 1), c j * Rk n j w) ^ 2 else 0) =
      ∑ k : Fin (2 * r + 1), ∑ j : Fin (2 * r + 1),
        c k * ((if InWindow n β w then piBin n w * Rk n k w * Rk n j w else 0) * c j) := by
    intro w
    split_ifs
    · rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      ring
    · simp
  simp_rw [e]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k _
  exact Finset.sum_comm

lemma norm_sq_u (n r : ℕ) (hr : 2 * r ≤ n) (c : Fin (2 * r + 1) → ℝ) :
    ∑ w ∈ Finset.range (n + 1), piBin n w * uF n r c w ^ 2 = ∑ j, c j ^ 2 := by
  unfold uF
  have e : ∀ w, piBin n w * (∑ j : Fin (2 * r + 1), c j * Rk n j w) ^ 2 =
      ∑ k : Fin (2 * r + 1), ∑ j : Fin (2 * r + 1), c k * c j * (piBin n w * Rk n k w * Rk n j w) := by
    intro w
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    ring
  simp_rw [e]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.range (n + 1)) (t := (Finset.univ : Finset (Fin (2 * r + 1))))]
  simp_rw [← Finset.mul_sum, orthonormal]
  apply Finset.sum_congr rfl; intro k _
  rw [Finset.sum_eq_single k]
  · have hk : (k : ℕ) ≤ n := by have := k.isLt; omega
    rw [if_pos ⟨rfl, hk⟩]; ring
  · intro j _ hjk
    rw [if_neg (fun h => hjk (Fin.ext h.1.symm))]; ring
  · simp

lemma tail_u (n r : ℕ) (β : ℝ) (hr : 2 * r ≤ n) (c : Fin (2 * r + 1) → ℝ) :
    ∑ w ∈ Finset.range (n + 1), (if InWindow n β w then 0 else piBin n w * uF n r c w ^ 2) ≤
      (2 : ℝ) ^ (2 * r) *
        (∑ w ∈ Finset.range (n + 1), (if InWindow n β w then 0 else piBin n w)) ^ ((1 : ℝ) / 3) *
        ∑ j, c j ^ 2 := by
  set N := ∑ j, c j ^ 2 with hN
  by_cases hN0 : N = 0
  · have hc : ∀ j, c j = 0 := by
      intro j
      have := Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (c j)) |>.mp hN0.symm.symm j
        (Finset.mem_univ j)
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    have hu : ∀ w, uF n r c w = 0 := by intro w; unfold uF; simp [hc]
    simp [hu, hN0]
  have hNpos : 0 < N := lt_of_le_of_ne (Finset.sum_nonneg fun j _ => sq_nonneg _) (Ne.symm hN0)
  set f : Polynomial ℝ := ∑ j : Fin (2 * r + 1),
    Polynomial.C (c j / Real.sqrt N / Real.sqrt (n.choose (j : ℕ) : ℝ)) * Kpoly n j with hf
  have hfdeg : f.natDegree ≤ 2 * r := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j _
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Kpoly_natDegree n j).trans ?_
    have := j.isLt; omega
  have hfeval : ∀ w, w ≤ n → f.eval (w : ℝ) = uF n r c w / Real.sqrt N := by
    intro w hw
    rw [hf, Polynomial.eval_finsetSum]
    unfold uF
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro j _
    rw [Polynomial.eval_mul, Polynomial.eval_C, Kpoly_eval n j w hw]
    unfold Rk; ring
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  have hnorm : ∑ w ∈ Finset.range (n + 1), piBin n w * f.eval (w : ℝ) ^ 2 = 1 := by
    rw [Finset.sum_congr rfl (fun w hw => by
      rw [hfeval w (by simp at hw; omega), div_pow, Real.sq_sqrt hNpos.le])]
    simp_rw [mul_div_assoc']
    rw [← Finset.sum_div, norm_sq_u n r hr c, ← hN, div_self hN0]
  set S := (Finset.range (n + 1)).filter (fun w => ¬ InWindow n β w) with hS
  have h33 := lemma_33 n (2 * r) f hfdeg hnorm S (Finset.filter_subset _ _)
  have e1 : ∑ w ∈ S, piBin n w * f.eval (w : ℝ) ^ 2 =
      (∑ w ∈ Finset.range (n + 1), (if InWindow n β w then 0 else piBin n w * uF n r c w ^ 2)) / N := by
    rw [hS, Finset.sum_filter, Finset.sum_div]
    apply Finset.sum_congr rfl; intro w hw
    by_cases hW : InWindow n β w
    · simp [hW]
    · rw [if_pos hW, if_neg hW, hfeval w (by simp at hw; omega), div_pow, Real.sq_sqrt hNpos.le]
      ring
  have e2 : ∑ w ∈ S, piBin n w =
      ∑ w ∈ Finset.range (n + 1), (if InWindow n β w then 0 else piBin n w) := by
    rw [hS, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro w _
    by_cases hW : InWindow n β w <;> simp [hW]
  rw [e1, e2, div_le_iff₀ hNpos] at h33
  linarith

end W42J

namespace W42J

open L30 W42K

lemma quad_lower (n r : ℕ) (β : ℝ) (hr : 2 * r ≤ n) (δ : ℝ)
    (hδ : (2 : ℝ) ^ (2 * r) *
      (∑ w ∈ Finset.range (n + 1), (if InWindow n β w then 0 else piBin n w)) ^ ((1 : ℝ) / 3) ≤ δ)
    (c : Fin (2 * r + 1) → ℝ) : (1 - δ) * ∑ j, c j ^ 2 ≤ c ⬝ᵥ (Hmat n r β *ᵥ c) := by
  rw [quad_H]
  have h1 := norm_sq_u n r hr c
  have h2 := tail_u n r β hr c
  have hsplit : ∑ w ∈ Finset.range (n + 1), (if InWindow n β w then piBin n w * uF n r c w ^ 2 else 0) =
      ∑ w ∈ Finset.range (n + 1), piBin n w * uF n r c w ^ 2 -
        ∑ w ∈ Finset.range (n + 1), (if InWindow n β w then 0 else piBin n w * uF n r c w ^ 2) := by
    rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro w _
    split_ifs <;> ring
  rw [hsplit, h1]
  have hN0 : 0 ≤ ∑ j, c j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have := mul_le_mul_of_nonneg_right hδ hN0
  linarith

lemma Ibeta_le_one (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1 / 2) : Ibeta β ≤ 1 := by
  unfold Ibeta H2
  have h1 := Real.binEntropy_nonneg (p := 1 / 2 - β) (by linarith) (by linarith)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have : 0 ≤ Real.binEntropy (1 / 2 - β) / Real.log 2 := div_nonneg h1 h2.le
  linarith

theorem main29 (α β : ℝ) (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1 / 2) (hI : 6 * α < Ibeta β) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, IsUnit (Hmat n (Nat.floor (α * n)) β).det ∧
      opNormR (Hmat n (Nat.floor (α * n)) β)⁻¹ ≤ 2 := by
  have hI1 := Ibeta_le_one β hβ0 hβ1
  set ε := Ibeta β / 3 - 2 * α with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  refine ⟨Nat.ceil (4 / (3 * ε)) + 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hnε : 4 / (3 * ε) ≤ n := by
    have h1 := Nat.le_ceil (4 / (3 * ε))
    have h2 : ((Nat.ceil (4 / (3 * ε)) + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at h2
    linarith
  have hnε' : 4 / 3 ≤ (n : ℝ) * ε := by
    rw [div_le_iff₀ (by positivity)] at hnε
    linarith
  set r := Nat.floor (α * n) with hrdef
  have hrα : (r : ℝ) ≤ α * n := Nat.floor_le (by positivity)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hr : 2 * r ≤ n := by
    have : (2 * r : ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  -- the tail term is at most 1/2
  have htail := tail_mass n hn1 β hβ0 hβ1
  set τ := ∑ w ∈ Finset.range (n + 1), (if InWindow n β w then 0 else piBin n w) with hτ
  have hτ0 : 0 ≤ τ := Finset.sum_nonneg fun w _ => by
    split_ifs
    · exact le_rfl
    · unfold piBin; positivity
  have hδ : (2 : ℝ) ^ (2 * r) * τ ^ ((1 : ℝ) / 3) ≤ 1 / 2 := by
    have hτ13 : τ ^ ((1 : ℝ) / 3) ≤ (2 * (2 : ℝ) ^ (-((n : ℝ) * Ibeta β))) ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow hτ0 htail (by norm_num)
    have e1 : (2 * (2 : ℝ) ^ (-((n : ℝ) * Ibeta β))) ^ ((1 : ℝ) / 3) =
        (2 : ℝ) ^ ((1 : ℝ) / 3 - (n : ℝ) * Ibeta β / 3) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_add (by norm_num)]
      congr 1; ring
    have e2 : (2 : ℝ) ^ (2 * r) ≤ (2 : ℝ) ^ ((n : ℝ) * (2 * α)) := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast; nlinarith
    calc (2 : ℝ) ^ (2 * r) * τ ^ ((1 : ℝ) / 3)
        ≤ (2 : ℝ) ^ ((n : ℝ) * (2 * α)) * (2 : ℝ) ^ ((1 : ℝ) / 3 - (n : ℝ) * Ibeta β / 3) := by
          rw [← e1]
          apply mul_le_mul e2 hτ13 (by positivity) (by positivity)
      _ = (2 : ℝ) ^ ((1 : ℝ) / 3 - (n : ℝ) * ε) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; rw [hε]; ring
      _ ≤ (2 : ℝ) ^ (-1 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num); linarith
      _ = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
  have hq : ∀ c : Fin (2 * r + 1) → ℝ, (1 / 2) * ∑ j, c j ^ 2 ≤ c ⬝ᵥ (Hmat n r β *ᵥ c) := by
    intro c
    have := quad_lower n r β hr (1 / 2) hδ c
    linarith
  -- invertibility
  have hinj : Function.Injective (Hmat n r β).mulVec := by
    intro a b hab
    have h0 : Hmat n r β *ᵥ (a - b) = 0 := by
      rw [Matrix.mulVec_sub]; exact sub_eq_zero.mpr hab
    have h1 := hq (a - b)
    rw [h0, dotProduct_zero] at h1
    have hs0 : 0 ≤ ∑ j, (a - b) j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    have hs : ∑ j, (a - b) j ^ 2 = 0 := by linarith
    funext j
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ((a - b) j))).mp hs j
      (Finset.mem_univ j)
    have : (a - b) j = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hj
    simpa [sub_eq_zero] using this
  have hunit : IsUnit (Hmat n r β) := Matrix.mulVec_injective_iff_isUnit.mp hinj
  have hdet : IsUnit (Hmat n r β).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  refine ⟨hdet, ?_⟩
  -- the operator norm bound
  unfold opNormR
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  rw [LinearMap.coe_toContinuousLinearMap']
  set v : Fin (2 * r + 1) → ℝ := WithLp.ofLp x with hv
  set c := (Hmat n r β)⁻¹ *ᵥ v with hc
  have hHc : Hmat n r β *ᵥ c = v := by
    rw [hc, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hq' := hq c
  rw [hHc] at hq'
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c v
  set A := ∑ j, c j ^ 2 with hA
  set B := ∑ j, v j ^ 2 with hB
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hD : c ⬝ᵥ v = ∑ j, c j * v j := rfl
  rw [hD] at hq'
  have hAB : A ≤ 4 * B := by
    by_cases hA0' : A = 0
    · rw [hA0']; linarith
    · have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA0')
      have h1 : A ^ 2 / 4 ≤ (∑ j, c j * v j) ^ 2 := by
        have : A / 2 ≤ ∑ j, c j * v j := by linarith
        have h2 : 0 ≤ A / 2 := by positivity
        nlinarith
      have h3 : A ^ 2 / 4 ≤ A * B := le_trans h1 hcs
      nlinarith
  have hnx : ‖x‖ = Real.sqrt B := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    apply Finset.sum_congr rfl; intro j _
    rw [Real.norm_eq_abs, sq_abs]
  have hny : ‖Matrix.toEuclideanLin (Hmat n r β)⁻¹ x‖ = Real.sqrt A := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    apply Finset.sum_congr rfl; intro j _
    rw [Real.norm_eq_abs, sq_abs]
    rfl
  rw [hnx, hny]
  calc Real.sqrt A ≤ Real.sqrt (4 * B) := Real.sqrt_le_sqrt hAB
    _ = 2 * Real.sqrt B := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]

end W42J

/-- **Lemma 29** (Invertibility of `H`; arXiv:2609.31596v1, Lemma 29, p. 74). If `I(β) > 6α`, then for
sufficiently large `n` the matrix `H` (Eq. (E17), `r = ⌊αn⌋`, window width `β`) is invertible with
`‖H^{−1}‖_op ≤ 2`. (`α > 0` and `β ∈ (0, 1/2)` are constants.) -/
theorem solution (α β : ℝ) (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1 / 2) (hI : 6 * α < Ibeta β) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, IsUnit (Hmat n (Nat.floor (α * n)) β).det ∧
      opNormR (Hmat n (Nat.floor (α * n)) β)⁻¹ ≤ 2 :=
  W42J.main29 α β hα hβ0 hβ1 hI
