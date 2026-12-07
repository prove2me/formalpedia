-- Prove2me | solution 1 for SqrtQueries.sqrt_clock
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T18:20:14.134484+00:00
-- url     : https://prove2.me/submissions/8c8ba018-ff14-41e3-bc6c-4d95c337bf2c

import Mathlib
import Definitions.hex_be.hex_5e.Def_SqrtQueries_clockOp

open Matrix

lemma sqrtClock_omega_sq (N : ℕ) [NeZero N] (j : ℕ) :
    (MagnonCode.AQEDC.omega (2 * N) ^ j) ^ 2 = MagnonCode.AQEDC.omega N ^ j := by
  unfold MagnonCode.AQEDC.omega
  rw [← pow_mul, mul_comm j 2, pow_mul, ← Complex.exp_nat_mul]
  congr 2
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  push_cast
  field_simp

lemma sqrtClock_omega_ne (N : ℕ) [NeZero N] (j : ℕ) :
    MagnonCode.AQEDC.omega (2 * N) ^ j ≠ 0 :=
  pow_ne_zero _ (Complex.exp_ne_zero _)

lemma sqrtClock_inj (N : ℕ) [NeZero N] :
    Function.Injective (fun j : Fin N => MagnonCode.AQEDC.omega N ^ (j : ℕ)) := by
  intro i k h
  have hp : IsPrimitiveRoot (MagnonCode.AQEDC.omega N) N := by
    unfold MagnonCode.AQEDC.omega
    exact Complex.isPrimitiveRoot_exp N (NeZero.ne N)
  exact Fin.ext (hp.pow_inj i.isLt k.isLt h)

theorem solution (N : ℕ) [NeZero N] (V : Matrix (Fin N) (Fin N) ℂ) :
    V * V = SqrtQueries.clockOp N ↔
      ∃ σ : Fin N → ℂ, (∀ j, σ j = 1 ∨ σ j = -1) ∧
        V = Matrix.diagonal σ * Matrix.diagonal (fun j : Fin N => MagnonCode.AQEDC.omega (2 * N) ^ (j : ℕ)) := by
  set b : Fin N → ℂ := fun j => MagnonCode.AQEDC.omega (2 * N) ^ (j : ℕ) with hb
  set d : Fin N → ℂ := fun j => MagnonCode.AQEDC.omega N ^ (j : ℕ) with hd
  have hbd : ∀ j, b j * b j = d j := fun j => by
    simp only [hb, hd, ← sq]; exact sqrtClock_omega_sq N j
  have hbne : ∀ j, b j ≠ 0 := fun j => sqrtClock_omega_ne N j
  have hD : SqrtQueries.clockOp N = Matrix.diagonal d := rfl
  constructor
  · intro hV
    rw [hD] at hV
    have hcomm : V * Matrix.diagonal d = Matrix.diagonal d * V := by
      rw [← hV, ← Matrix.mul_assoc, Matrix.mul_assoc]
    have hoff : ∀ i j, i ≠ j → V i j = 0 := by
      intro i j hij
      have := congrFun (congrFun hcomm i) j
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at this
      have hne : d j - d i ≠ 0 := sub_ne_zero.mpr (fun h => hij ((sqrtClock_inj N) h).symm)
      have : V i j * (d j - d i) = 0 := by rw [mul_sub]; linear_combination this
      exact (mul_eq_zero.mp this).resolve_right hne
    have hVdiag : V = Matrix.diagonal (fun j => V j j) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · rw [hoff i j hij, Matrix.diagonal_apply_ne _ hij]
    have hsq : ∀ j, V j j * V j j = d j := by
      intro j
      have := congrFun (congrFun hV j) j
      rw [hVdiag, Matrix.diagonal_mul_diagonal] at this
      simpa using this
    refine ⟨fun j => V j j / b j, ?_, ?_⟩
    · intro j
      have h1 : (V j j / b j) * (V j j / b j) = 1 := by
        rw [div_mul_div_comm, hsq, ← hbd, div_self (mul_ne_zero (hbne j) (hbne j))]
      have : (V j j / b j - 1) * (V j j / b j + 1) = 0 := by linear_combination h1
      rcases mul_eq_zero.mp this with h | h
      · left; linear_combination h
      · right; linear_combination h
    · rw [Matrix.diagonal_mul_diagonal]
      conv_lhs => rw [hVdiag]
      congr 1
      funext j
      rw [div_mul_cancel₀ _ (hbne j)]
  · rintro ⟨σ, hσ, rfl⟩
    rw [hD, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext j
    have hs : σ j * σ j = 1 := by rcases hσ j with h | h <;> rw [h] <;> norm_num
    rw [← hbd]
    linear_combination (b j * b j) * hs
