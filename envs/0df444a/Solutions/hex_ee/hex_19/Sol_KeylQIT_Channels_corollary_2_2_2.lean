-- Prove2me | solution 1 for KeylQIT.Channels.corollary_2_2_2
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:06:51.955139+00:00
-- url     : https://prove2.me/submissions/0b0c75c9-2bb0-4d98-9075-a81f7f0530f6

import Mathlib
import Definitions.hex_0e.hex_f1.Def_KeylQIT_Channels_partialTrace
import Definitions.hex_b5.hex_78.Def_KeylQIT_Channels_IsDensityOperator

open scoped Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder

open KeylQIT.Channels in
theorem solution {n : Type} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ)
    (hρ : IsDensityOperator ρ) :
    ∃ (n' : Type) (_ : Fintype n') (Ψ : n × n' → ℂ), star Ψ ⬝ᵥ Ψ = 1 ∧
      partialTrace (ketbra Ψ) = ρ := by
  obtain ⟨hpsd, htr⟩ := hρ
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hpsd.nonneg
  refine ⟨n, inferInstance, fun p => star (B p.2 p.1), ?_, ?_⟩
  · rw [← htr, hB]
    simp only [dotProduct, Pi.star_apply, star_star, Matrix.trace, Matrix.diag,
      Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun a _ => ?_))
    ring
  · rw [hB]
    ext i j
    simp only [partialTrace, ketbra, Matrix.vecMulVec_apply, Pi.star_apply, star_star,
      Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply]
