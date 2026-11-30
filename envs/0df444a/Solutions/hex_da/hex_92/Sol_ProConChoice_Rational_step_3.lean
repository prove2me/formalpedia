-- Prove2me | solution 1 for ProConChoice.Rational.step_3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-28T12:23:20.576301+00:00
-- url     : https://prove2.me/submissions/44707d89-536a-47c4-a7d2-7e01bcd36384

import Mathlib
import Definitions.hex_bf.hex_10.Def_ProConChoice_Rational_RandomChoice
import Theorems.hex_e7.hex_83.Thm_ProConChoice_Rational_lemma_3

open Finset ProConChoice.Rational

lemma s3_pow_le (k : ℕ) (hk : 3 ≤ k) : 2 * 2 ^ k ≤ 3 * k.factorial := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [Nat.factorial_succ, pow_succ]
    nlinarith [Nat.factorial_pos k]

/-- `2^k + k · (k-1)!/(n-k+1) ≤ 2·k!` for `2 < k < n`. -/
lemma s3_arith (n k : ℕ) (hk : 2 < k) (hkn : k < n) :
    (2 : ℝ) ^ k + k * (((k - 1).factorial : ℝ) / ((n : ℝ) - k + 1)) ≤ 2 * (k.factorial : ℝ) := by
  have hd : (2 : ℝ) ≤ (n : ℝ) - k + 1 := by
    have : (k : ℝ) + 1 ≤ n := by exact_mod_cast hkn
    linarith
  have hkf : (k : ℝ) * ((k - 1).factorial : ℝ) = k.factorial := by
    exact_mod_cast Nat.mul_factorial_pred (by omega)
  have h1 : (k : ℝ) * (((k - 1).factorial : ℝ) / ((n : ℝ) - k + 1)) ≤ k.factorial / 2 := by
    rw [← mul_div_assoc, hkf]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hd
  have h2 : (2 : ℝ) * 2 ^ k ≤ 3 * k.factorial := by exact_mod_cast s3_pow_le k (by omega)
  linarith

theorem solution {X : Type*} [Fintype X] [DecidableEq X]
    (p : X → Finset X → ℝ) (hp : IsRCF p) (k : ℕ) (hk : 2 < k) (hkn : k < Fintype.card X)
    (lam : (Fin k ↪ X) → ℝ) (hrep : Represents k lam p)
    (h33 : ∀ T : Finset X, T.card + k = Fintype.card X + 1 → ∀ y ∈ T,
      ∑ π ∈ (Finset.univ : Finset (Fin k ↪ X)).filter
          (fun π => π ⟨k - 1, by omega⟩ = y ∧ ∀ i : Fin k, (i : ℕ) < k - 1 → π i ∉ T), |lam π|
        ≤ |mobiusQ p y T| + ((k - 1).factorial : ℝ) / ((Fintype.card X : ℝ) - k + 1))
    (S : Finset X) (hS : S.card + k = Fintype.card X) :
    ∑ π ∈ (Finset.univ : Finset (Fin k ↪ X)).filter (fun π => ∀ i, π i ∉ S), |lam π|
      + ∑ x ∈ S, |mobiusQ p x S| ≤ 2 * (k.factorial : ℝ) := by
  have hlast : k - 1 < k := by omega
  have hSc : Sᶜ.card = k := by rw [card_compl]; omega
  have hne : S.Nonempty := card_pos.mp (by omega)
  -- regroup the prefixes avoiding `S` by their last entry `y ∉ S`
  have hfib : ∑ π ∈ (univ : Finset (Fin k ↪ X)).filter (fun π => ∀ i, π i ∉ S), |lam π| =
      ∑ y ∈ Sᶜ, ∑ π ∈ ((univ : Finset (Fin k ↪ X)).filter (fun π => ∀ i, π i ∉ S)).filter
        (fun π => π ⟨k - 1, hlast⟩ = y), |lam π| :=
    (sum_fiberwise_of_maps_to (fun π hπ => by
      simp only [mem_filter, mem_univ, true_and] at hπ
      simpa using hπ _) _).symm
  -- each fiber is the set `Q_k(y, S ∪ {y})` of (33)
  have hfiber : ∀ y ∈ Sᶜ, ∑ π ∈ ((univ : Finset (Fin k ↪ X)).filter (fun π => ∀ i, π i ∉ S)).filter
        (fun π => π ⟨k - 1, hlast⟩ = y), |lam π| ≤
      |mobiusQ p y S| + ((k - 1).factorial : ℝ) / ((Fintype.card X : ℝ) - k + 1) := by
    intro y hy
    have hyS : y ∉ S := by simpa using hy
    have hT : (insert y S).card + k = Fintype.card X + 1 := by
      rw [card_insert_of_notMem hyS]; omega
    have h := h33 (insert y S) hT y (mem_insert_self y S)
    have hq : mobiusQ p y (insert y S) = mobiusQ p y S := by
      unfold mobiusQ; rw [insert_idem]
    rw [hq] at h
    have hset : ((univ : Finset (Fin k ↪ X)).filter (fun π => ∀ i, π i ∉ S)).filter
          (fun π => π ⟨k - 1, hlast⟩ = y) =
        (univ : Finset (Fin k ↪ X)).filter
          (fun π => π ⟨k - 1, hlast⟩ = y ∧ ∀ i : Fin k, (i : ℕ) < k - 1 → π i ∉ insert y S) := by
      ext π
      simp only [mem_filter, mem_univ, true_and, mem_insert, not_or]
      constructor
      · rintro ⟨hπ, hl⟩
        refine ⟨hl, fun i hi => ⟨fun h => ?_, hπ i⟩⟩
        rw [← hl] at h
        have := congrArg Fin.val (π.injective h)
        simp only at this
        omega
      · rintro ⟨hl, hπ⟩
        refine ⟨fun i => ?_, hl⟩
        by_cases hi : (i : ℕ) < k - 1
        · exact (hπ i hi).2
        · have : i = ⟨k - 1, hlast⟩ := Fin.ext (by show (i : ℕ) = k - 1; omega)
          rw [this, hl]; exact hyS
    rw [hset]; exact h
  have hl3 := lemma_3 p hp S hne
  rw [show Fintype.card X - S.card = k by omega] at hl3
  calc ∑ π ∈ (univ : Finset (Fin k ↪ X)).filter (fun π => ∀ i, π i ∉ S), |lam π|
        + ∑ x ∈ S, |mobiusQ p x S|
      ≤ ∑ y ∈ Sᶜ, (|mobiusQ p y S| + ((k - 1).factorial : ℝ) / ((Fintype.card X : ℝ) - k + 1))
        + ∑ x ∈ S, |mobiusQ p x S| := by
        rw [hfib]; exact add_le_add_left (sum_le_sum hfiber) _
    _ = ∑ x, |mobiusQ p x S| +
        k * (((k - 1).factorial : ℝ) / ((Fintype.card X : ℝ) - k + 1)) := by
        rw [sum_add_distrib, sum_const, hSc, nsmul_eq_mul, ← sum_compl_add_sum S]; ring
    _ ≤ (2 : ℝ) ^ k + k * (((k - 1).factorial : ℝ) / ((Fintype.card X : ℝ) - k + 1)) := by
        linarith
    _ ≤ 2 * (k.factorial : ℝ) := s3_arith _ k hk hkn
