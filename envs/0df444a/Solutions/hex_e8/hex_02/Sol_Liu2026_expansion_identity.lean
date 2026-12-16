-- Prove2me | solution 1 for Liu2026.expansion_identity
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T22:43:40.372153+00:00
-- url     : https://prove2.me/submissions/3b718ca7-a667-4f2e-b91f-a4f2412a3b06

import Definitions.hex_54.hex_9b.Def_Liu2026_Defs
set_option autoImplicit false
set_option autoImplicit false
namespace Liu2026
open Matrix
open scoped ComplexOrder

theorem expansion_identity_arch (n k : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (Q : Matrix (Fin n) (Fin 2) ℂ) (hQ : IsFrame Q) (Qp : Matrix (Fin n) (Fin k) ℂ)
    (hQp : Qpᴴ * Q = 0) (Y : Matrix (Fin k) (Fin 2) ℂ) (lam t : ℝ) :
    (Q + (t : ℂ) • (Qp * Y))ᴴ * (A - (lam : ℂ) • 1) * (Q + (t : ℂ) • (Qp * Y)) =
      (Qᴴ * A * Q - (lam : ℂ) • 1) + (t : ℂ) • (Yᴴ * (Qpᴴ * A * Q) + (Qpᴴ * A * Q)ᴴ * Y) +
        ((t : ℂ) ^ 2) • (Yᴴ * (Qpᴴ * (A - (lam : ℂ) • 1) * Qp) * Y) := by
  have hQp' : Qᴴ * Qp = 0 := by
    have := congrArg conjTranspose hQp
    simpa [conjTranspose_mul] using this
  have hz : Qᴴ * (Qp * Y) = 0 := by rw [← Matrix.mul_assoc, hQp', Matrix.zero_mul]
  have hAh : Aᴴ = A := hA
  have ht : star (t : ℂ) = t := Complex.conj_ofReal t
  unfold IsFrame at hQ
  simp only [conjTranspose_add, conjTranspose_smul, conjTranspose_mul, ht, hAh,
    Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc, hQ, hQp,
    Matrix.mul_zero, smul_zero, conjTranspose_conjTranspose, hz]
  module


end Liu2026

open Matrix

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Liu2026 in
theorem solution (n k : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (Q : Matrix (Fin n) (Fin 2) ℂ) (hQ : IsFrame Q) (Qp : Matrix (Fin n) (Fin k) ℂ)
    (hQp : Qpᴴ * Q = 0) (Y : Matrix (Fin k) (Fin 2) ℂ) (lam t : ℝ) :
    (Q + (t : ℂ) • (Qp * Y))ᴴ * (A - (lam : ℂ) • 1) * (Q + (t : ℂ) • (Qp * Y)) =
      (Qᴴ * A * Q - (lam : ℂ) • 1) + (t : ℂ) • (Yᴴ * (Qpᴴ * A * Q) + (Qpᴴ * A * Q)ᴴ * Y) +
        ((t : ℂ) ^ 2) • (Yᴴ * (Qpᴴ * (A - (lam : ℂ) • 1) * Qp) * Y) := by
  apply Liu2026.expansion_identity_arch <;> assumption
