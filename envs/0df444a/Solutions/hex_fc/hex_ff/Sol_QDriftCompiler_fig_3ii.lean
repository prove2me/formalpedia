-- Prove2me | solution 1 for QDriftCompiler.fig_3ii
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:14:17.156115+00:00
-- url     : https://prove2.me/submissions/0842d7bb-2c92-4d00-9e56-53bedd3caaac

import Mathlib
import Definitions.hex_d4.hex_8a.Def_QDriftCompiler_Channels

open scoped Matrix ComplexOrder Kronecker ENNReal
open QDriftCompiler

noncomputable section

private lemma control_blocks {d : ℕ} (R A Q B : Op d) :
    controlled R * ((1 : Op 2) ⊗ₖ A) * controlled Q * ((1 : Op 2) ⊗ₖ B) =
      proj0 ⊗ₖ (A * B) + proj1 ⊗ₖ (R * A * Q * B) := by
  have hz : (!![0, 0; 0, 0] : Op 2) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hp : proj0 * proj0 = proj0 ∧ proj0 * proj1 = 0 ∧
      proj1 * proj0 = 0 ∧ proj1 * proj1 = proj1 := by
    simp only [proj0, proj1, Matrix.mul_fin_two, zero_mul, one_mul, zero_add, add_zero, hz,
      and_self]
  obtain ⟨h00, h01, h10, h11⟩ := hp
  simp only [controlled, add_mul, mul_add, ← Matrix.mul_kronecker_mul, one_mul, mul_one,
    h00, h01, h10, h11, Matrix.zero_kronecker, add_zero, zero_add]

theorem solution {d : ℕ} (H Q : Op d) (hH : H.IsHermitian) (hHQ : H * Q = -(Q * H))
    (hQ : Q * Qᴴ = 1) (τ : ℝ) :
    controlled Qᴴ * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
          NormedSpace.exp ((-((τ / 2 : ℝ) : ℂ) * Complex.I) • H)) *
        controlled Q * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
          NormedSpace.exp ((((τ / 2 : ℝ) : ℂ) * Complex.I) • H)) =
      controlled (NormedSpace.exp (((τ : ℂ) * Complex.I) • H)) := by
  clear hH -- The identity does not require Hermiticity.
  let A := (((τ / 2 : ℝ) : ℂ) * Complex.I) • H
  have hneg : (-((τ / 2 : ℝ) : ℂ) * Complex.I) • H = -A := by
    rw [neg_mul, neg_smul]
  have hsum : A + A = ((τ : ℂ) * Complex.I) • H := by
    unfold A
    rw [← add_smul, ← add_mul, ← Complex.ofReal_add, add_halves]
  have hsem : SemiconjBy Q A (-A) := by
    unfold SemiconjBy A
    rw [neg_mul, Matrix.smul_mul, Matrix.mul_smul, hHQ, smul_neg, neg_neg]
  have hmove : NormedSpace.exp (-A) * Q = Q * NormedSpace.exp A := by
    symm
    open scoped Matrix.Norms.Operator in
      exact hsem.exp_right
  have hcancel : NormedSpace.exp (-A) * NormedSpace.exp A = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl A).neg_left, neg_add_cancel,
      NormedSpace.exp_zero]
  rw [control_blocks, hneg, hcancel, mul_assoc Qᴴ _ Q, hmove, ← mul_assoc Qᴴ Q,
    mul_eq_one_comm.mp hQ, one_mul, ← Matrix.exp_add_of_commute A A (Commute.refl A), hsum]
  rfl
