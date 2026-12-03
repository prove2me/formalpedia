-- Prove2me | solution 1 for QMomentMatch.FirstBound.lemma_3_4
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:30:53.900007+00:00
-- url     : https://prove2.me/submissions/9d013e50-9f31-4629-9051-58b7831a3704

import Definitions.hex_63.hex_0a.Def_QMomentMatch_FirstBound_Basic
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators
open QMomentMatch.FirstBound

private theorem monomial_cancellation (A r : ℕ) (π ν : Fin (A + 1) → ℝ)
    (hπ : IsProbVec π) (hν : IsProbVec ν)
    (hmom : ∀ k : ℕ, 1 ≤ k → k ≤ r - 1 → moment ν k = moment π k)
    (k : ℕ) (hk : k < r) :
    (∑ s : Fin (A + 1), (ν s - π s) * ((s : ℕ) : ℝ) ^ k) = 0 := by
  by_cases hk0 : k = 0
  · subst k
    simp only [pow_zero, mul_one, Finset.sum_sub_distrib, hν.2, hπ.2, sub_self]
  · calc
      _ = moment ν k - moment π k := by
        simp only [moment, sub_mul, Finset.sum_sub_distrib]
      _ = 0 := sub_eq_zero.mpr (hmom k (by omega) (by omega))

private theorem polynomial_cancellation (A r : ℕ) (π ν : Fin (A + 1) → ℝ)
    (hπ : IsProbVec π) (hν : IsProbVec ν)
    (hmom : ∀ k : ℕ, 1 ≤ k → k ≤ r - 1 → moment ν k = moment π k)
    (f : Polynomial ℝ) (hf : f.natDegree < r) :
    (∑ s : Fin (A + 1), (ν s - π s) * f.eval ((s : ℕ) : ℝ)) = 0 := by
  classical
  simp_rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k hk
  have hkr : k < r := lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) hf
  calc
    _ = f.coeff k * (∑ s : Fin (A + 1), (ν s - π s) * ((s : ℕ) : ℝ) ^ k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      ring
    _ = 0 := by rw [monomial_cancellation A r π ν hπ hν hmom k hkr, mul_zero]

private theorem binomial_cancellation (A r : ℕ) (π ν : Fin (A + 1) → ℝ)
    (hπ : IsProbVec π) (hν : IsProbVec ν)
    (hmom : ∀ k : ℕ, 1 ≤ k → k ≤ r - 1 → moment ν k = moment π k)
    (k : ℕ) (hk : k < r) :
    (∑ s : Fin (A + 1), (ν s - π s) * (((s : ℕ).choose k : ℕ) : ℝ)) = 0 := by
  simp_rw [Nat.cast_choose_eq_descPochhammer_div ℝ, div_eq_mul_inv, ← mul_assoc]
  rw [← Finset.sum_mul,
    polynomial_cancellation A r π ν hπ hν hmom (descPochhammer ℝ k)
      (by simpa only [descPochhammer_natDegree] using hk), zero_mul]

private theorem moment_basis_cancellation (A r : ℕ) (π ν : Fin (A + 1) → ℝ)
    (hπ : IsProbVec π) (hν : IsProbVec ν)
    (hmom : ∀ k : ℕ, 1 ≤ k → k ≤ r - 1 → moment ν k = moment π k)
    (φ : ℕ → ℕ → ℝ)
    (hφ : φ = (fun ℓ s : ℕ => (s : ℝ) ^ ℓ) ∨
      φ = (fun ℓ s : ℕ => ((s.choose ℓ : ℕ) : ℝ)))
    (D : ℕ) (a : ℕ → ℝ) (q : Fin (A + 1) → ℝ)
    (hq : ∀ s : Fin (A + 1), q s = ∑ ℓ ∈ Finset.range (D + 1), a ℓ * φ ℓ s) :
    (∑ s, (ν s - π s) * q s) =
      ∑ ℓ ∈ Finset.Icc r D, (∑ s : Fin (A + 1), (ν s - π s) * φ ℓ s) * a ℓ := by
  have hcancel (ℓ : ℕ) (hℓ : ℓ < r) :
      (∑ s : Fin (A + 1), (ν s - π s) * φ ℓ s) = 0 := by
    rcases hφ with hφ | hφ
    · rw [hφ]
      exact monomial_cancellation A r π ν hπ hν hmom ℓ hℓ
    · rw [hφ]
      exact binomial_cancellation A r π ν hπ hν hmom ℓ hℓ
  calc
    _ = ∑ ℓ ∈ Finset.range (D + 1),
        (∑ s : Fin (A + 1), (ν s - π s) * φ ℓ s) * a ℓ := by
      simp_rw [hq, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro ℓ _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro s _
      ring
    _ = _ := by
      symm
      apply Finset.sum_subset
      · intro ℓ hℓ
        simp only [Finset.mem_Icc, Finset.mem_range] at *
        omega
      · intro ℓ hℓ hnot
        have hlow : ℓ < r := by
          simp only [Finset.mem_Icc, Finset.mem_range] at *
          omega
        rw [hcancel ℓ hlow, zero_mul]



set_option autoImplicit false
open scoped BigOperators

namespace QMomentMatch.FirstBound

private theorem basis_moment_abs_bound (A : ℕ) (ν π : Fin (A + 1) → ℝ)
    (φ : ℕ → ℕ → ℝ)
    (hφ : φ = (fun ℓ s : ℕ => (s : ℝ) ^ ℓ) ∨
      φ = (fun ℓ s : ℕ => ((s.choose ℓ : ℕ) : ℝ))) :
    ∀ ℓ : ℕ, |∑ s : Fin (A + 1), (ν s - π s) * φ ℓ s| ≤
      (∑ s, |ν s - π s|) * φ ℓ A := by
  intro ℓ
  have hbound : ∀ s : Fin (A + 1), 0 ≤ φ ℓ s ∧ φ ℓ s ≤ φ ℓ A := by
    rcases hφ with rfl | rfl
    · intro s
      exact ⟨pow_nonneg (Nat.cast_nonneg _) _,
        pow_le_pow_left₀ (Nat.cast_nonneg _)
          (Nat.cast_le.mpr (Nat.le_of_lt_succ s.isLt)) _⟩
    · intro s
      exact ⟨Nat.cast_nonneg _,
        Nat.cast_le.mpr (Nat.choose_le_choose ℓ (Nat.le_of_lt_succ s.isLt))⟩
  calc
    |∑ s : Fin (A + 1), (ν s - π s) * φ ℓ s| ≤
        ∑ s : Fin (A + 1), |(ν s - π s) * φ ℓ s| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s : Fin (A + 1), |ν s - π s| * φ ℓ s := by
      apply Finset.sum_congr rfl
      intro s _
      rw [abs_mul, abs_of_nonneg (hbound s).1]
    _ ≤ ∑ s : Fin (A + 1), |ν s - π s| * φ ℓ A := by
      apply Finset.sum_le_sum
      intro s _
      exact mul_le_mul_of_nonneg_left (hbound s).2 (abs_nonneg _)
    _ = (∑ s : Fin (A + 1), |ν s - π s|) * φ ℓ A :=
      (Finset.sum_mul _ _ _).symm

end QMomentMatch.FirstBound

theorem solution (A r : ℕ) (hA : 1 ≤ A) (hr : 1 ≤ r) (π ν : Fin (A + 1) → ℝ)
    (hπ : IsProbVec π) (hν : IsProbVec ν)
    (hmom : ∀ k : ℕ, 1 ≤ k → k ≤ r - 1 → moment ν k = moment π k)
    (φ : ℕ → ℕ → ℝ)
    (hφ : φ = (fun ℓ s : ℕ => (s : ℝ) ^ ℓ) ∨ φ = (fun ℓ s : ℕ => ((s.choose ℓ : ℕ) : ℝ)))
    (D : ℕ) (a : ℕ → ℝ) (q : Fin (A + 1) → ℝ)
    (hq : ∀ s : Fin (A + 1), q s = ∑ ℓ ∈ Finset.range (D + 1), a ℓ * φ ℓ s) :
    ∑ s, (ν s - π s) * q s =
        ∑ ℓ ∈ Finset.Icc r D, (∑ s : Fin (A + 1), (ν s - π s) * φ ℓ s) * a ℓ ∧
      ∀ ℓ : ℕ, |∑ s : Fin (A + 1), (ν s - π s) * φ ℓ s| ≤ (∑ s, |ν s - π s|) * φ ℓ A  := by
  exact ⟨moment_basis_cancellation A r π ν hπ hν hmom φ hφ D a q hq,
    QMomentMatch.FirstBound.basis_moment_abs_bound A ν π φ hφ⟩
