-- Prove2me | solution 1 for PvsNP.single_period_digit_intersection_iff_subset_sum
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T17:16:28.100763+00:00
-- url     : https://prove2.me/submissions/a68ecc80-d097-4408-87df-3736244e3c72

import Mathlib

set_option autoImplicit false

namespace PvsNP.DyadicSinglePeriodSubset

def digitValue (base : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: tail => d + base * digitValue base tail

theorem digitValue_foldr (base : ℕ) (digits : List ℕ) :
    digitValue base digits = digits.foldr (fun d acc => d + base * acc) 0 := by
  induction digits with
  | nil => rfl
  | cons d tail ih =>
      rw [digitValue, List.foldr_cons, ih]

def Chooses (weights digits : List ℕ) : Prop :=
  List.Forall₂ (fun weight digit : ℕ => digit = 0 ∨ digit = weight) weights digits

theorem digitValue_mod_pred (m : ℕ) (digits : List ℕ) :
    digitValue (m + 1) digits % m = digits.sum % m := by
  induction digits with
  | nil => simp [digitValue]
  | cons d tail ih =>
      simp only [digitValue, List.sum_cons, Nat.add_mul, Nat.one_mul]
      calc
        _ = (d + digitValue (m + 1) tail) % m := by
          rw [← Nat.add_assoc, Nat.add_right_comm d]
          simp
        _ = _ := by rw [Nat.add_mod d, ih, ← Nat.add_mod d]

theorem choice_sum_le {weights digits : List ℕ} (chosen : Chooses weights digits) :
    digits.sum ≤ weights.sum := by
  induction chosen with
  | nil => simp
  | @cons w d ws ds hd rest ih =>
      rw [List.sum_cons, List.sum_cons]
      exact Nat.add_le_add (by rcases hd with h | h <;> omega) ih

theorem choice_lengths {weights digits : List ℕ} (chosen : Chooses weights digits) :
    digits.length = weights.length := chosen.length_eq.symm

theorem all_digits_lt {weights digits : List ℕ} (m : ℕ)
    (chosen : Chooses weights digits) (fit : weights.sum < m) :
    ∀ d ∈ digits, d < m + 1 := by
  intro d hd
  have sumDigit : d ≤ digits.sum :=
    List.single_le_sum (fun n _ => Nat.zero_le n) d hd
  have chooser := choice_sum_le chosen
  omega

theorem digitValue_lt {base : ℕ} (digits : List ℕ)
    (fit : ∀ d ∈ digits, d < base) :
    digitValue base digits < base ^ digits.length := by
  induction digits with
  | nil => simp [digitValue]
  | cons d rest ih =>
      have digitFit := fit d List.mem_cons_self
      have restFit := ih (fun t ht => fit t (List.mem_cons_of_mem _ ht))
      rw [digitValue, List.length_cons, pow_succ']
      have bound := Nat.mul_le_mul_left base (Nat.succ_le_of_lt restFit)
      rw [Nat.mul_succ] at bound
      omega

/-- The intersection of a digit-constrained word and one periodic marker
stream exists exactly when one subset of weights sums to the target. -/
theorem single_period_intersection_iff_subset_sum
    (weights : List ℕ) (m target : ℕ)
    (sum_small : weights.sum < m) (target_small : target < m) :
    (∃ d : List ℕ, Chooses weights d ∧
        digitValue (m + 1) d < (m + 1) ^ weights.length ∧
        digitValue (m + 1) d % m = target) ↔
      (∃ d : List ℕ, Chooses weights d ∧ d.sum = target) := by
  constructor
  · rintro ⟨d, choices, _, matching⟩
    have small : d.sum < m := (choice_sum_le choices).trans_lt sum_small
    rw [digitValue_mod_pred, Nat.mod_eq_of_lt small] at matching
    exact ⟨d, choices, matching⟩
  · rintro ⟨d, choices, matching⟩
    have fits := all_digits_lt m choices sum_small
    have length := choice_lengths choices
    have bound := digitValue_lt d fits
    rw [length] at bound
    refine ⟨d, choices, bound, ?_⟩
    rw [digitValue_mod_pred, matching, Nat.mod_eq_of_lt target_small]

end PvsNP.DyadicSinglePeriodSubset

theorem solution (weights : List ℕ) (m target : ℕ) (sum_small : weights.sum < m) (target_small : target < m) :
    let chooses := List.Forall₂ (fun weight digit : ℕ => digit = 0 ∨ digit = weight) weights
    let value := fun d : List ℕ => d.foldr (fun x r => x + (m + 1) * r) 0
    (∃ d : List ℕ, chooses d ∧ value d < (m + 1) ^ weights.length ∧ value d % m = target) ↔
      (∃ d : List ℕ, chooses d ∧ d.sum = target) := by
  simpa only [PvsNP.DyadicSinglePeriodSubset.digitValue_foldr,
    PvsNP.DyadicSinglePeriodSubset.Chooses] using
    PvsNP.DyadicSinglePeriodSubset.single_period_intersection_iff_subset_sum weights m target sum_small target_small
