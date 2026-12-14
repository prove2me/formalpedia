-- Prove2me | solution 1 for QEntropyRemainder.eq_2_4
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:42:04.193678+00:00
-- url     : https://prove2.me/submissions/22ad46bc-c248-426f-b391-bbc17388044a

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_5b.hex_e2.Def_QEntropyRemainder_MatrixFunctions
import Definitions.hex_2e.hex_0b.Def_QEntropyRemainder_PartialTrace

open scoped Matrix ComplexOrder Kronecker MatrixOrder
open QAlgorithms (IsDensityMatrix)
open QEntropyRemainder (msqrt)

private lemma msqrt_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) : msqrt A * msqrt A = A := by
  unfold msqrt
  rw [← cfc_mul Real.sqrt Real.sqrt A Real.continuous_sqrt.continuousOn
    Real.continuous_sqrt.continuousOn]
  refine (cfc_congr ?_).trans (cfc_id' ℝ A hA.isHermitian)
  intro x hx
  exact Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hA.nonneg hx)

theorem solution {n : Type*} [Fintype n] [DecidableEq n] (ρ σ : Matrix n n ℂ)
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    (msqrt ρ * msqrt σ).trace = 1 - (1 / 2 : ℂ) * ((msqrt ρ - msqrt σ) ^ 2).trace := by
  rw [pow_two, sub_mul, mul_sub, mul_sub, msqrt_mul_self hρ.1, msqrt_mul_self hσ.1,
    Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, hρ.2, hσ.2,
    Matrix.trace_mul_comm (msqrt σ) (msqrt ρ)]
  ring
