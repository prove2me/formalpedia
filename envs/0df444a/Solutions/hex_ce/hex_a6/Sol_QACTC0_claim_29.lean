-- Prove2me | solution 1 for QACTC0.claim_29
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:20:00.849211+00:00
-- url     : https://prove2.me/submissions/0e158758-0975-4569-b062-fd3a6175d0ff

import Mathlib
import Definitions.hex_67.hex_ed.Def_QACTC0_WStates

set_option autoImplicit false
open GeoQAC GeoQAC.Supplement QACTC0 Matrix

open QACTC0

namespace C29

open Finset

variable {n m : ℕ}

lemma matA_apply (a : Fin m → Fin n) (j : Fin m) (i : Fin n) :
    matA a (j, i) = decide (a j = i) := rfl

lemma matA_inj : Function.Injective (@matA n m) := by
  intro a a' h
  funext j
  have := congrFun h (j, a j)
  simp only [matA_apply, decide_true] at this
  exact (of_decide_eq_true this.symm).symm

lemma col_weight (a : Fin m → Fin n) (j : Fin m) :
    hammingWeight (fun i => matA a (j, i)) = 1 := by
  unfold hammingWeight
  rw [Finset.card_eq_one]
  refine ⟨a j, ?_⟩
  ext i
  simp [matA_apply, eq_comm]

lemma exists_matA (y : Fin m × Fin n → Bool)
    (h : ∀ j, hammingWeight (fun i => y (j, i)) = 1) : ∃ a : Fin m → Fin n, y = matA a := by
  have h' : ∀ j, ∃ i, (univ.filter fun i => y (j, i) = true) = {i} := fun j =>
    Finset.card_eq_one.mp (h j)
  choose a ha using h'
  refine ⟨a, ?_⟩
  funext p
  obtain ⟨j, i⟩ := p
  rw [matA_apply]
  have hmem : i ∈ (univ.filter fun i => y (j, i) = true) ↔ i ∈ ({a j} : Finset (Fin n)) := by
    rw [ha j]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hmem
  by_cases hyi : y (j, i) = true
  · rw [hyi]; exact (decide_eq_true (hmem.mp hyi).symm).symm
  · have : ¬ a j = i := fun h => hyi (hmem.mpr h.symm)
    simp only [Bool.not_eq_true] at hyi
    rw [hyi]; exact (decide_eq_false this).symm

lemma neg_one_pow_card (s : Finset (Fin n)) (p : Fin n → Prop) [DecidablePred p] :
    (-1 : ℂ) ^ (s.filter p).card = ∏ i ∈ s, (if p i then -1 else 1) := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

/-- The number of maps `a : Fin m → Fin n` constant equal to `i` on `J`. -/
lemma card_const_on (J : Finset (Fin m)) (i : Fin n) :
    (univ.filter fun a : Fin m → Fin n => ∀ j ∈ J, a j = i).card = n ^ (m - J.card) := by
  classical
  rw [Finset.card_filter]
  have h1 : ∀ a : Fin m → Fin n, (if ∀ j ∈ J, a j = i then 1 else 0 : ℕ) =
      ∏ j, (if j ∈ J then (if a j = i then 1 else 0) else 1 : ℕ) := by
    intro a
    have : ∀ j, (if j ∈ J then (if a j = i then 1 else 0) else 1 : ℕ) =
        (if (j ∈ J → a j = i) then 1 else 0 : ℕ) := by
      intro j; by_cases hj : j ∈ J <;> by_cases ha : a j = i <;> simp [hj, ha]
    rw [Finset.prod_congr rfl (fun j _ => this j), Finset.prod_boole]
    simp
  rw [Finset.sum_congr rfl (fun a _ => h1 a)]
  rw [← Fintype.prod_sum (fun j v => (if j ∈ J then (if v = i then 1 else 0) else 1 : ℕ))]
  have h2 : ∀ j : Fin m, ∑ v : Fin n, (if j ∈ J then (if v = i then 1 else 0) else 1 : ℕ) =
      if j ∈ J then 1 else n := by
    intro j
    by_cases hj : j ∈ J
    · simp [hj]
    · simp [hj]
  rw [Finset.prod_congr rfl (fun j _ => h2 j), Finset.prod_ite, Finset.prod_const_one, one_mul,
    Finset.prod_const]
  congr 1
  have : (univ.filter fun j => j ∉ J) = Jᶜ := by ext; simp
  rw [this, Finset.card_compl, Fintype.card_fin]

end C29

open C29 Finset

theorem solution :
    ∀ n m t : ℕ, 1 ≤ n → 2 * Real.exp 1 * (m : ℝ) ≤ (n : ℝ) * (t : ℝ) → ∀ x : Fin n → Bool,
      Real.sqrt (∑ y, ‖rhoState n m t x y - wxPow n m x y‖ ^ 2) ≤
        2 * Real.sqrt n * (2 : ℝ) ^ (-((t : ℝ) / 2)) := by
  intro n m t hn hmt x
  classical
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnpos
  -- the summand
  obtain ⟨F, hF⟩ : ∃ F : (Fin m × Fin n → Bool) → ℝ,
      F = fun y => ‖rhoState n m t x y - wxPow n m x y‖ ^ 2 := ⟨_, rfl⟩
  have hFy : ∀ y, ‖rhoState n m t x y - wxPow n m x y‖ ^ 2 = F y := by intro y; rw [hF]
  simp_rw [hFy]
  -- the summand vanishes off the configurations `A_a`
  have hsupp : ∀ y, (∀ a, y ≠ matA a) → F y = 0 := by
    intro y hy
    have hρ : rhoState n m t x y = 0 := by
      simp only [rhoState]
      rw [if_neg]
      push_neg
      exact hy
    have hW : wxPow n m x y = 0 := by
      have : ∃ j, hammingWeight (fun i => y (j, i)) ≠ 1 := by
        by_contra hcon
        push_neg at hcon
        obtain ⟨a, ha⟩ := exists_matA y hcon
        exact hy a ha
      obtain ⟨j, hj⟩ := this
      simp only [wxPow]
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp only [wxState]
      rw [if_neg hj]
    rw [hF]; simp [hρ, hW]
  have hsum : ∑ y, F y = ∑ a : Fin m → Fin n, F (matA a) := by
    rw [← Finset.sum_image (fun a _ b _ h => matA_inj h)]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro y _ hy
    apply hsupp
    intro a ha
    apply hy
    rw [ha]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ a)
  rw [hsum]
  -- the values on `A_a`
  have hρval : ∀ a : Fin m → Fin n, rhoState n m t x (matA a) =
      ((Real.sqrt n : ℂ) ^ m)⁻¹ * (-1 : ℂ) ^ (univ.filter fun i =>
        x i = true ∧ truncParity m t (fun j => matA a (j, i)) = true).card := by
    intro a
    simp only [rhoState]
    rw [if_pos ⟨a, rfl⟩]
  have hWval : ∀ a : Fin m → Fin n, wxPow n m x (matA a) =
      ∏ j : Fin m, (((Real.sqrt n : ℂ))⁻¹ * (-1 : ℂ) ^ (univ.filter fun i =>
        x i = true ∧ matA a (j, i) = true).card) := by
    intro a
    simp only [wxPow, wxState]
    apply Finset.prod_congr rfl
    intro j _
    rw [if_pos (col_weight a j)]
  -- a crude bound for every `a`
  have hcrude : ∀ a : Fin m → Fin n, F (matA a) ≤ 4 / (n : ℝ) ^ m := by
    intro a
    rw [hF]
    simp only
    rw [hρval, hWval]
    have h1 : ‖((Real.sqrt n : ℂ) ^ m)⁻¹ * (-1 : ℂ) ^ (univ.filter fun i =>
        x i = true ∧ truncParity m t (fun j => matA a (j, i)) = true).card‖ =
        (Real.sqrt n ^ m)⁻¹ := by
      rw [norm_mul, norm_inv, norm_pow, norm_pow, norm_neg, norm_one, one_pow, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsq]
    have h2 : ‖∏ j : Fin m, (((Real.sqrt n : ℂ))⁻¹ * (-1 : ℂ) ^ (univ.filter fun i =>
        x i = true ∧ matA a (j, i) = true).card)‖ = (Real.sqrt n ^ m)⁻¹ := by
      rw [norm_prod]
      have : ∀ j : Fin m, ‖((Real.sqrt n : ℂ))⁻¹ * (-1 : ℂ) ^ (univ.filter fun i =>
          x i = true ∧ matA a (j, i) = true).card‖ = (Real.sqrt n)⁻¹ := by
        intro j
        rw [norm_mul, norm_inv, norm_pow, norm_neg, norm_one, one_pow, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsq]
      rw [Finset.prod_congr rfl (fun j _ => this j), Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, inv_pow]
    have h3 := norm_sub_le (((Real.sqrt n : ℂ) ^ m)⁻¹ * (-1 : ℂ) ^ (univ.filter fun i =>
        x i = true ∧ truncParity m t (fun j => matA a (j, i)) = true).card)
      (∏ j : Fin m, (((Real.sqrt n : ℂ))⁻¹ * (-1 : ℂ) ^ (univ.filter fun i =>
        x i = true ∧ matA a (j, i) = true).card))
    rw [h1, h2] at h3
    have h4 : (Real.sqrt n ^ m)⁻¹ + (Real.sqrt n ^ m)⁻¹ = 2 * (Real.sqrt n ^ m)⁻¹ := by ring
    rw [h4] at h3
    have h5 : (2 * (Real.sqrt n ^ m)⁻¹) ^ 2 = 4 / (n : ℝ) ^ m := by
      rw [mul_pow, inv_pow, ← pow_mul, mul_comm m 2, pow_mul, Real.sq_sqrt hnpos.le]
      ring
    rw [← h5]
    exact pow_le_pow_left₀ (norm_nonneg _) h3 2
  -- the summand vanishes when every occupied row with `x_i = 1` has weight `≤ t`
  have hgood : ∀ a : Fin m → Fin n,
      (∀ i, x i = true → (univ.filter fun j => a j = i).card ≤ t) → F (matA a) = 0 := by
    intro a ha
    have hrow : ∀ i, hammingWeight (fun j => matA a (j, i)) = (univ.filter fun j => a j = i).card := by
      intro i
      unfold hammingWeight
      congr 1
      ext j
      simp [matA_apply]
    -- the sign of `W_x^{⊗m}`
    have hsignW : ∀ j : Fin m, (-1 : ℂ) ^ (univ.filter fun i => x i = true ∧ matA a (j, i) = true).card =
        if x (a j) = true then -1 else 1 := by
      intro j
      have hset : (univ.filter fun i => x i = true ∧ matA a (j, i) = true) =
          if x (a j) = true then {a j} else ∅ := by
        ext i
        by_cases hx : x (a j) = true
        · rw [if_pos hx]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, matA_apply,
            decide_eq_true_eq, Finset.mem_singleton]
          constructor
          · rintro ⟨_, h⟩; exact h.symm
          · rintro rfl; exact ⟨hx, rfl⟩
        · rw [if_neg hx]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, matA_apply,
            decide_eq_true_eq, Finset.notMem_empty, iff_false, not_and]
          intro hxi hai
          rw [hai] at hx
          exact hx hxi
      rw [hset]
      by_cases hx : x (a j) = true <;> simp [hx]
    have hW : wxPow n m x (matA a) = ((Real.sqrt n : ℂ) ^ m)⁻¹ *
        ∏ i : Fin n, (if x i = true then (-1 : ℂ) else 1) ^ (univ.filter fun j => a j = i).card := by
      rw [hWval, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        inv_pow]
      congr 1
      rw [Finset.prod_congr rfl (fun j _ => hsignW j)]
      -- regroup the product over `j` by the value `a j`
      have hre : ∀ j : Fin m, (if x (a j) = true then (-1 : ℂ) else 1) =
          ∏ i : Fin n, (if a j = i then (if x i = true then (-1 : ℂ) else 1) else 1) := by
        intro j
        rw [Finset.prod_ite_eq]
        simp
      rw [Finset.prod_congr rfl (fun j _ => hre j), Finset.prod_comm]
      apply Finset.prod_congr rfl
      intro i _
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    have hρ : rhoState n m t x (matA a) = ((Real.sqrt n : ℂ) ^ m)⁻¹ *
        ∏ i : Fin n, (if x i = true ∧ truncParity m t (fun j => matA a (j, i)) = true then
          (-1 : ℂ) else 1) := by
      rw [hρval, neg_one_pow_card]
    have heq : rhoState n m t x (matA a) = wxPow n m x (matA a) := by
      rw [hρ, hW]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      by_cases hx : x i = true
      · have hc := ha i hx
        have htp : truncParity m t (fun j => matA a (j, i)) =
            decide (Odd (univ.filter fun j => a j = i).card) := by
          unfold truncParity parityFn
          rw [hrow i]
          have : (univ.filter fun j => matA a (j, i) = true) = (univ.filter fun j => a j = i) := by
            ext j; simp [matA_apply]
          rw [this]
          simp [hc]
        rw [htp]
        simp only [hx, true_and, if_true, decide_eq_true_eq]
        rcases Nat.even_or_odd (univ.filter fun j => a j = i).card with he | ho
        · rw [if_neg (Nat.not_odd_iff_even.mpr he), he.neg_one_pow]
        · rw [if_pos ho, ho.neg_one_pow]
      · simp [hx]
    rw [hF]
    simp only
    rw [heq, sub_self, norm_zero]
    norm_num
  -- bad configurations
  set bad : (Fin m → Fin n) → Prop :=
    fun a => ¬ ∀ i, x i = true → (univ.filter fun j => a j = i).card ≤ t with hbad
  have hsum_le : ∑ a : Fin m → Fin n, F (matA a) ≤
      ((univ.filter bad).card : ℝ) * (4 / (n : ℝ) ^ m) := by
    calc ∑ a : Fin m → Fin n, F (matA a)
        ≤ ∑ a : Fin m → Fin n, (if bad a then 4 / (n : ℝ) ^ m else 0) := by
          apply Finset.sum_le_sum
          intro a _
          by_cases h : bad a
          · rw [if_pos h]; exact hcrude a
          · rw [if_neg h]
            have : ∀ i, x i = true → (univ.filter fun j => a j = i).card ≤ t := by
              by_contra hc; exact h hc
            rw [hgood a this]
      _ = ((univ.filter bad).card : ℝ) * (4 / (n : ℝ) ^ m) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hcount : (univ.filter bad).card ≤ n * m.choose (t + 1) * n ^ (m - (t + 1)) := by
    have hsub : (univ.filter bad) ⊆ ((univ : Finset (Fin n)) ×ˢ
        (univ : Finset (Fin m)).powersetCard (t + 1)).biUnion
          (fun p => univ.filter fun a : Fin m → Fin n => ∀ j ∈ p.2, a j = p.1) := by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hbad] at ha
      push_neg at ha
      obtain ⟨i, _, hi⟩ := ha
      obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq (show t + 1 ≤
        (univ.filter fun j => a j = i).card by omega)
      simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_powersetCard, Finset.subset_univ, Finset.mem_filter]
      refine ⟨(i, J), hJcard, ?_⟩
      intro j hj
      have := hJsub hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this
    calc (univ.filter bad).card
        ≤ (((univ : Finset (Fin n)) ×ˢ (univ : Finset (Fin m)).powersetCard (t + 1)).biUnion
          (fun p => univ.filter fun a : Fin m → Fin n => ∀ j ∈ p.2, a j = p.1)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ p ∈ (univ : Finset (Fin n)) ×ˢ (univ : Finset (Fin m)).powersetCard (t + 1),
          (univ.filter fun a : Fin m → Fin n => ∀ j ∈ p.2, a j = p.1).card :=
          Finset.card_biUnion_le
      _ = ∑ p ∈ (univ : Finset (Fin n)) ×ˢ (univ : Finset (Fin m)).powersetCard (t + 1),
          n ^ (m - (t + 1)) := by
          apply Finset.sum_congr rfl
          intro p hp
          rw [card_const_on]
          simp only [Finset.mem_product, Finset.mem_powersetCard] at hp
          rw [hp.2.2]
      _ = n * m.choose (t + 1) * n ^ (m - (t + 1)) := by
          rw [Finset.sum_const, Finset.card_product, Finset.card_powersetCard, Finset.card_univ,
            Finset.card_univ, Fintype.card_fin, Fintype.card_fin, smul_eq_mul]
  -- the arithmetic
  have hfinal : ∑ a : Fin m → Fin n, F (matA a) ≤ 4 * n * (1 / 2 : ℝ) ^ t := by
    refine le_trans hsum_le ?_
    have hcR : ((univ.filter bad).card : ℝ) ≤ (n * m.choose (t + 1) * n ^ (m - (t + 1)) : ℕ) := by
      exact_mod_cast hcount
    have h4 : (0 : ℝ) ≤ 4 / (n : ℝ) ^ m := by positivity
    refine le_trans (mul_le_mul_of_nonneg_right hcR h4) ?_
    push_cast
    rcases lt_or_ge m (t + 1) with hlt | hge
    · rw [Nat.choose_eq_zero_of_lt hlt]; simp
    · -- `C(m, t+1) ≤ (n/2)^(t+1)`
      have hC : ((m.choose (t + 1) : ℕ) : ℝ) ≤ ((n : ℝ) / 2) ^ (t + 1) := by
        have h1 : ((m.choose (t + 1) : ℕ) : ℝ) ≤ (m : ℝ) ^ (t + 1) / ((t + 1).factorial : ℝ) :=
          Nat.choose_le_pow_div (t + 1) m
        have h2 : ((t + 1 : ℕ) : ℝ) ^ (t + 1) / ((t + 1).factorial : ℝ) ≤
            Real.exp ((t + 1 : ℕ) : ℝ) :=
          Real.pow_div_factorial_le_exp _ (by positivity) (t + 1)
        have hfac : (0 : ℝ) < ((t + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
        have ht1 : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := by positivity
        have hexp : Real.exp ((t + 1 : ℕ) : ℝ) = Real.exp 1 ^ (t + 1) := by
          rw [← Real.exp_nat_mul, mul_one]
        rw [hexp] at h2
        -- m^(t+1)/(t+1)! ≤ (m e/(t+1))^(t+1)
        have h3 : (m : ℝ) ^ (t + 1) / ((t + 1).factorial : ℝ) ≤
            ((m : ℝ) * Real.exp 1 / ((t + 1 : ℕ) : ℝ)) ^ (t + 1) := by
          rw [div_pow, mul_pow, div_le_div_iff₀ hfac (by positivity)]
          rw [div_le_iff₀ hfac] at h2
          have hm0 : (0 : ℝ) ≤ (m : ℝ) ^ (t + 1) := by positivity
          calc (m : ℝ) ^ (t + 1) * ((t + 1 : ℕ) : ℝ) ^ (t + 1)
              ≤ (m : ℝ) ^ (t + 1) * (Real.exp 1 ^ (t + 1) * ((t + 1).factorial : ℝ)) :=
                mul_le_mul_of_nonneg_left h2 hm0
            _ = (m : ℝ) ^ (t + 1) * Real.exp 1 ^ (t + 1) * ((t + 1).factorial : ℝ) := by ring
        have h5 : (m : ℝ) * Real.exp 1 / ((t + 1 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
          rw [div_le_div_iff₀ ht1 (by norm_num)]
          push_cast
          nlinarith [hmt, Real.exp_pos 1]
        have h6 : 0 ≤ (m : ℝ) * Real.exp 1 / ((t + 1 : ℕ) : ℝ) := by positivity
        calc ((m.choose (t + 1) : ℕ) : ℝ) ≤ (m : ℝ) ^ (t + 1) / ((t + 1).factorial : ℝ) := h1
          _ ≤ ((m : ℝ) * Real.exp 1 / ((t + 1 : ℕ) : ℝ)) ^ (t + 1) := h3
          _ ≤ ((n : ℝ) / 2) ^ (t + 1) := pow_le_pow_left₀ h6 h5 _
      have hnm : (n : ℝ) ^ (m - (t + 1)) * (n : ℝ) ^ (t + 1) = (n : ℝ) ^ m := by
        rw [← pow_add, Nat.sub_add_cancel hge]
      have hnpow : (0 : ℝ) < (n : ℝ) ^ (t + 1) := by positivity
      have hnm' : (n : ℝ) ^ (m - (t + 1)) / (n : ℝ) ^ m = 1 / (n : ℝ) ^ (t + 1) := by
        rw [← hnm]; field_simp
      calc (n : ℝ) * ((m.choose (t + 1) : ℕ) : ℝ) * (n : ℝ) ^ (m - (t + 1)) * (4 / (n : ℝ) ^ m)
          = 4 * (n : ℝ) * ((m.choose (t + 1) : ℕ) : ℝ) *
              ((n : ℝ) ^ (m - (t + 1)) / (n : ℝ) ^ m) := by ring
        _ = 4 * (n : ℝ) * ((m.choose (t + 1) : ℕ) : ℝ) / (n : ℝ) ^ (t + 1) := by
            rw [hnm']; ring
        _ ≤ 4 * (n : ℝ) * ((n : ℝ) / 2) ^ (t + 1) / (n : ℝ) ^ (t + 1) := by
            apply div_le_div_of_nonneg_right _ hnpow.le
            apply mul_le_mul_of_nonneg_left hC; positivity
        _ = 2 * (n : ℝ) * (1 / 2 : ℝ) ^ t := by
            field_simp
            ring
        _ ≤ 4 * (n : ℝ) * (1 / 2 : ℝ) ^ t := by
            have : (0 : ℝ) ≤ (n : ℝ) * (1 / 2 : ℝ) ^ t := by positivity
            nlinarith
  -- square roots
  have hrpow : (2 : ℝ) ^ (-((t : ℝ) / 2)) = Real.sqrt ((1 / 2 : ℝ) ^ t) := by
    rw [Real.sqrt_eq_rpow, one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num),
      ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  rw [hrpow]
  calc Real.sqrt (∑ a : Fin m → Fin n, F (matA a)) ≤ Real.sqrt (4 * n * (1 / 2 : ℝ) ^ t) :=
        Real.sqrt_le_sqrt hfinal
    _ = 2 * Real.sqrt n * Real.sqrt ((1 / 2 : ℝ) ^ t) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
        congr 1
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
