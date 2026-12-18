-- Prove2me | solution 1 for SecretaryAdvice.Samples.claim_ii
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-17T20:28:19.953483+00:00
-- url     : https://prove2.me/submissions/e16bde8a-286d-469a-9c62-89e9f511d50f

import Mathlib
import Definitions.hex_11.hex_61.Def_SecretaryAdvice_Samples_LP

open SecretaryAdvice.Samples Finset

namespace SecrSolB

lemma Icc_prod (f : ℕ → ℝ) (a : ℕ) : ∏ t ∈ Icc 1 a, f t = ∏ k ∈ range a, f (k + 1) := by
  have e : Icc 1 a = Ico 1 (a + 1) := by ext x; simp only [mem_Icc, mem_Ico]; omega
  rw [e, Finset.prod_Ico_eq_prod_range]
  simp only [Nat.add_sub_cancel]
  exact Finset.prod_congr rfl (fun k _ => by rw [add_comm])

lemma hockey (a n : ℕ) :
    ∑ s ∈ range (n + 1), ∏ k ∈ range a, ((s : ℝ) + k + 1) =
      (∏ k ∈ range (a + 1), ((n : ℝ) + k + 1)) / (a + 1) := by
  induction n with
  | zero =>
    simp only [zero_add, sum_range_one, Nat.cast_zero]
    rw [prod_range_succ]
    have : (0:ℝ) + a + 1 ≠ 0 := by positivity
    field_simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    have h1 : ∏ k ∈ range (a + 1), ((n : ℝ) + k + 1) =
        ((n:ℝ) + 0 + 1) * ∏ k ∈ range a, ((n : ℝ) + ((k + 1 : ℕ) : ℝ) + 1) := by
      rw [prod_range_succ', mul_comm]; simp
    have h2 : ∏ k ∈ range (a + 1), (((n + 1 : ℕ) : ℝ) + k + 1) =
        (∏ k ∈ range a, (((n + 1 : ℕ) : ℝ) + k + 1)) * (((n + 1 : ℕ) : ℝ) + a + 1) := by
      rw [prod_range_succ]
    have h3 : ∏ k ∈ range a, ((n : ℝ) + ((k + 1 : ℕ) : ℝ) + 1) =
        ∏ k ∈ range a, (((n + 1 : ℕ) : ℝ) + k + 1) := by
      refine prod_congr rfl (fun k _ => ?_); push_cast; ring
    rw [h1, h2, h3]
    have : (a : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    push_cast
    ring

lemma coef_sum (j s' i : ℕ) (hi : 1 ≤ i) :
    ∑ s ∈ range (s' + 1), cCoef j s' i s = 1 / (i : ℝ) := by
  obtain ⟨a, rfl⟩ : ∃ a, i = a + 1 := ⟨i - 1, by omega⟩
  have hsimp : ∀ s ∈ range (s' + 1), cCoef j s' (a + 1) s =
      1 / ((s' : ℝ) + 1) * ((∏ k ∈ range a, ((s : ℝ) + k + 1)) /
        ∏ k ∈ range a, ((s' : ℝ) + k + 2)) := by
    intro s hs
    have hss : s ≤ s' := by rw [mem_range] at hs; omega
    unfold cCoef
    rw [if_pos hss, Nat.add_sub_cancel, Icc_prod, ← prod_div_distrib]
    congr 1
    refine prod_congr rfl (fun k _ => ?_)
    push_cast; ring_nf
  rw [sum_congr rfl hsimp, ← mul_sum, ← sum_div, hockey a s']
  have hQ : ∏ k ∈ range (a + 1), ((s' : ℝ) + k + 1) =
      ((s' : ℝ) + 1) * ∏ k ∈ range a, ((s' : ℝ) + k + 2) := by
    rw [prod_range_succ', mul_comm]
    simp only [Nat.cast_zero, add_zero]
    congr 1
    refine prod_congr rfl (fun k _ => ?_); push_cast; ring
  rw [hQ]
  have hQpos : 0 < ∏ k ∈ range a, ((s' : ℝ) + k + 2) :=
    prod_pos (fun k _ => by positivity)
  have : (s' : ℝ) + 1 ≠ 0 := by positivity
  have : (a : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp

variable (k istar sstar : ℕ) (δ : ℝ)

lemma delta_eq (i s : ℕ) : delta k istar sstar δ i s =
    if istar ≤ i then (if i = istar ∧ s = sstar then -δ else 0)
    else -∑ j ∈ Ioc i istar, ∑ s' ∈ Icc s k,
      delta k istar sstar δ j s' * cCoef j s' i s := by
  rw [delta]
  split_ifs
  · rfl
  · rfl
  · congr 1
    exact Finset.sum_attach (Ioc i istar)
      (fun j => ∑ s' ∈ Icc s k, delta k istar sstar δ j s' * cCoef j s' i s)

lemma delta_above (i s : ℕ) (hs : sstar < s) : delta k istar sstar δ i s = 0 := by
  induction h : istar - i using Nat.strong_induction_on generalizing i s with
  | _ n ih =>
    rw [delta_eq]
    split_ifs with h1 h2
    · exact absurd h2.2 (by omega)
    · rfl
    · rw [neg_eq_zero]
      refine sum_eq_zero (fun j hj => sum_eq_zero (fun s' hs' => ?_))
      rw [mem_Ioc] at hj
      rw [mem_Icc] at hs'
      rw [ih (istar - j) (by omega) j s' (by omega) rfl, zero_mul]

end SecrSolB

open SecrSolB in
theorem solution (k istar sstar : ℕ) (δ : ℝ) (hsstar : sstar ≤ k) (histar : 2 ≤ istar)
    (hδ : 0 ≤ δ) (i : ℕ) (hi : 1 ≤ i) (hii : i ≤ istar) :
    cumChange k istar sstar δ i = -δ * (((i : ℝ) - 1) / ((istar : ℝ) - 1)) ∧
      cumChange k istar sstar δ i ≤ 0 := by
  set row : ℕ → ℝ := fun j => ∑ s ∈ range (sstar + 1), delta k istar sstar δ j s with hrow
  have hcum : ∀ i, cumChange k istar sstar δ i = ∑ j ∈ Icc i istar, row j := fun i => rfl
  -- row at istar
  have hrow_top : row istar = -δ := by
    simp only [hrow]
    rw [sum_eq_single sstar]
    · rw [delta_eq, if_pos le_rfl, if_pos ⟨rfl, rfl⟩]
    · intro s _ hs
      rw [delta_eq, if_pos le_rfl, if_neg (fun h => hs h.2)]
    · intro h; exact absurd (mem_range.2 (Nat.lt_succ_self sstar)) h
  -- recursion for rows below istar
  have hrow_rec : ∀ i, 1 ≤ i → i < istar →
      row i = -(1 / (i : ℝ)) * ∑ j ∈ Ioc i istar, row j := by
    intro i hi1 hi2
    simp only [hrow]
    have step1 : ∀ s ∈ range (sstar + 1), delta k istar sstar δ i s =
        -∑ j ∈ Ioc i istar, ∑ s' ∈ range (sstar + 1),
          delta k istar sstar δ j s' * cCoef j s' i s := by
      intro s hs
      rw [delta_eq, if_neg (by omega)]
      congr 1
      refine sum_congr rfl (fun j _ => ?_)
      -- both sums equal the sum over range (k + 1)
      have e1 : ∑ s' ∈ Icc s k, delta k istar sstar δ j s' * cCoef j s' i s =
          ∑ s' ∈ range (k + 1), delta k istar sstar δ j s' * cCoef j s' i s := by
        apply sum_subset
        · intro x hx; rw [mem_Icc] at hx; rw [mem_range]; omega
        · intro x hx1 hx
          rw [mem_range] at hx1
          rw [mem_Icc] at hx
          have : x < s := by omega
          unfold cCoef; rw [if_neg (by omega), mul_zero]
      have e2 : ∑ s' ∈ range (sstar + 1), delta k istar sstar δ j s' * cCoef j s' i s =
          ∑ s' ∈ range (k + 1), delta k istar sstar δ j s' * cCoef j s' i s := by
        apply sum_subset
        · intro x hx; rw [mem_range] at hx ⊢; omega
        · intro x _ hx
          rw [mem_range] at hx
          rw [delta_above k istar sstar δ j x (by omega), zero_mul]
      rw [e1, e2]
    rw [sum_congr rfl step1, sum_neg_distrib, sum_comm, mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl (fun j _ => ?_)
    rw [sum_comm]
    have : ∀ s' ∈ range (sstar + 1), ∑ s ∈ range (sstar + 1),
        delta k istar sstar δ j s' * cCoef j s' i s = delta k istar sstar δ j s' * (1 / (i : ℝ)) := by
      intro s' hs'
      rw [← mul_sum]
      congr 1
      rw [← coef_sum j s' i hi1]
      symm
      apply sum_subset
      · intro x hx; rw [mem_range] at hx ⊢; rw [mem_range] at hs'; omega
      · intro x _ hx
        rw [mem_range] at hx
        unfold cCoef; rw [if_neg (by omega)]
    rw [sum_congr rfl this, ← sum_mul]
    ring
  -- main induction
  have main : ∀ n, ∀ i, istar - i = n → 1 ≤ i → i ≤ istar →
      cumChange k istar sstar δ i = -δ * (((i : ℝ) - 1) / ((istar : ℝ) - 1)) := by
    intro n
    induction n with
    | zero =>
      intro i hn hi1 hi2
      have : i = istar := by omega
      subst this
      rw [hcum, Icc_self, sum_singleton, hrow_top]
      have : (i : ℝ) - 1 ≠ 0 := by
        have : (2:ℝ) ≤ i := by exact_mod_cast histar
        linarith
      field_simp
    | succ n ih =>
      intro i hn hi1 hi2
      have hlt : i < istar := by omega
      have hnext := ih (i + 1) (by omega) (by omega) (by omega)
      have hsplit : cumChange k istar sstar δ i = row i + cumChange k istar sstar δ (i + 1) := by
        rw [hcum, hcum]
        have e : Icc i istar = insert i (Icc (i + 1) istar) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        rw [e, sum_insert (by simp)]
      have hIoc : ∑ j ∈ Ioc i istar, row j = cumChange k istar sstar δ (i + 1) := by
        rw [hcum]
        have e : Ioc i istar = Icc (i + 1) istar := by ext x; simp only [mem_Icc, mem_Ioc]; omega
        rw [e]
      rw [hsplit, hrow_rec i hi1 hlt, hIoc, hnext]
      have hi1' : (1:ℝ) ≤ i := by exact_mod_cast hi1
      have hi0 : (i : ℝ) ≠ 0 := by linarith
      have hs0 : (istar : ℝ) - 1 ≠ 0 := by
        have : (2:ℝ) ≤ istar := by exact_mod_cast histar
        linarith
      push_cast
      field_simp
      ring
  have heq := main (istar - i) i rfl hi hii
  refine ⟨heq, ?_⟩
  rw [heq]
  have h1 : (0:ℝ) ≤ (i : ℝ) - 1 := by
    have : (1:ℝ) ≤ i := by exact_mod_cast hi
    linarith
  have h2 : (0:ℝ) < (istar : ℝ) - 1 := by
    have : (2:ℝ) ≤ istar := by exact_mod_cast histar
    linarith
  have := div_nonneg h1 h2.le
  nlinarith
