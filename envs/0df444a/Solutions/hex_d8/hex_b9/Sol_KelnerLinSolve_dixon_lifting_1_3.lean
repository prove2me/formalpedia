-- Prove2me | solution 1 for KelnerLinSolve.dixon_lifting_1_3
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:22:05.703205+00:00
-- url     : https://prove2.me/submissions/c6a8c9fa-b667-4beb-97aa-77aa524f1c46

import Mathlib
import Definitions.hex_28.hex_28.Def_KelnerLinSolve_dixonRes

set_option autoImplicit false

open Matrix KelnerLinSolve

private theorem dixon_step_divisible_p2m {n : ℕ}
    (M C : Matrix (Fin n) (Fin n) ℤ) (R : ℤ) (v : Fin n → ℤ)
    (hMC : ∀ i j, R ∣ (M * C - 1) i j) (r : Fin n) :
    R ∣ v r - (M *ᵥ dixonDigitOf C R v) r := by
  let d : Fin n → ℤ := dixonDigitOf C R v
  have hleft : R ∣ (M *ᵥ ((C *ᵥ v) - d)) r := by
    change R ∣ ∑ k, M r k * ((C *ᵥ v) k - d k)
    apply Finset.dvd_sum
    intro k hk
    exact Int.dvd_mul_of_dvd_right Int.dvd_self_sub_emod
  have hright : R ∣ ((M * C - 1) *ᵥ v) r := by
    change R ∣ ∑ k, (M * C - 1) r k * v k
    apply Finset.dvd_sum
    intro k hk
    exact Int.dvd_mul_of_dvd_left (hMC r k)
  have hsub := Int.dvd_sub hleft hright
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.sub_mulVec,
    Matrix.one_mulVec] at hsub
  change R ∣ (((M * C) *ᵥ v) r - (M *ᵥ d) r) -
    (((M * C) *ᵥ v) r - v r) at hsub
  have heq : (((M * C) *ᵥ v) r - (M *ᵥ d) r) -
      (((M * C) *ᵥ v) r - v r) = v r - (M *ᵥ d) r := by ring
  rw [heq] at hsub
  exact hsub

theorem solution {n : ℕ} (M C : Matrix (Fin n) (Fin n) ℤ) (R : ℤ) (b : Fin n → ℤ)
    (hR : 2 ≤ R) (hMC : ∀ i j, R ∣ (M * C - 1) i j) :
    (∀ (i : ℕ) (r : Fin n), 0 ≤ dixonDigit M C R b i r ∧ dixonDigit M C R b i r < R) ∧
    (∀ i : ℕ, R • dixonRes M C R b (i + 1) = dixonRes M C R b i - M *ᵥ dixonDigit M C R b i) ∧
    (∀ k : ℕ, M *ᵥ dixonPrefix M C R b k = b - R ^ k • dixonRes M C R b k) ∧
    (∀ (k : ℕ) (r : Fin n), R ^ k ∣ (M *ᵥ dixonPrefix M C R b k) r - b r) := by
  have hRpos : 0 < R := lt_of_lt_of_le (by decide : (0 : ℤ) < 2) hR
  have hdigits : ∀ (i : ℕ) (r : Fin n),
      0 ≤ dixonDigit M C R b i r ∧ dixonDigit M C R b i r < R := by
    intro i r
    exact ⟨Int.emod_nonneg _ (ne_of_gt hRpos), Int.emod_lt_of_pos _ hRpos⟩
  have hstep : ∀ i : ℕ,
      R • dixonRes M C R b (i + 1) =
        dixonRes M C R b i - M *ᵥ dixonDigit M C R b i := by
    intro i
    funext r
    change R * ((dixonRes M C R b i r -
      (M *ᵥ dixonDigitOf C R (dixonRes M C R b i)) r) / R) =
      dixonRes M C R b i r - (M *ᵥ dixonDigitOf C R (dixonRes M C R b i)) r
    exact Int.mul_ediv_cancel_of_dvd
      (dixon_step_divisible_p2m M C R (dixonRes M C R b i) hMC r)
  have hprefix : ∀ k : ℕ,
      M *ᵥ dixonPrefix M C R b k = b - R ^ k • dixonRes M C R b k := by
    intro k
    induction k with
    | zero => simp [dixonPrefix, dixonRes]
    | succ k ih =>
        have hprefix_succ : dixonPrefix M C R b (k + 1) =
            dixonPrefix M C R b k + R ^ k • dixonDigit M C R b k := by
          simp only [dixonPrefix, Finset.sum_range_succ]
        rw [hprefix_succ, Matrix.mulVec_add, Matrix.mulVec_smul, ih]
        calc
          b - R ^ k • dixonRes M C R b k + R ^ k • (M *ᵥ dixonDigit M C R b k) =
              b - R ^ k • (dixonRes M C R b k - M *ᵥ dixonDigit M C R b k) := by
                rw [smul_sub]
                abel
          _ = b - R ^ k • (R • dixonRes M C R b (k + 1)) := by rw [← hstep k]
          _ = b - R ^ (k + 1) • dixonRes M C R b (k + 1) := by
                rw [smul_smul, pow_succ]
  refine ⟨hdigits, hstep, hprefix, ?_⟩
  intro k r
  rw [hprefix k]
  change R ^ k ∣ (b r - R ^ k * dixonRes M C R b k r) - b r
  refine ⟨-dixonRes M C R b k r, ?_⟩
  ring
