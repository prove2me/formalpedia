-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P34.diagonal_trace_distance
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:45:19.064841+00:00
-- url     : https://prove2.me/submissions/17b79808-e773-41a0-9b71-89ce8aac76b0

import Definitions.hex_af.hex_4e.Def_QAlgorithms_Defs_QuantumOutputMetrics
import Definitions.hex_6d.hex_4a.Def_QAlgorithms_Papers_Independent_Support50_P38
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Tactic
set_option autoImplicit false
noncomputable section
open scoped Matrix ComplexOrder MatrixOrder
open QAlgorithms QAlgorithms.Papers.Independent.Support50.P38

private theorem traceNorm_diagonal {I : Type*} [Fintype I] [DecidableEq I]
    (x : I → ℝ) : traceNorm (Matrix.diagonal (fun i => (x i : ℂ))) = ∑ i, |x i| := by
  let M : Matrix I I ℂ := Matrix.diagonal (fun i => (x i : ℂ))
  let A : Matrix I I ℂ := Matrix.diagonal (fun i => ((|x i| : ℝ) : ℂ))
  have hA : 0 ≤ A := (Matrix.PosSemidef.diagonal (fun i => by
    change (0 : ℂ) ≤ ((|x i| : ℝ) : ℂ)
    exact Complex.zero_le_real.mpr (abs_nonneg _))).nonneg
  have hAA : A * A = Mᴴ * M := by
    simp only [A, M, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    exact congrArg Complex.ofReal (abs_mul_abs_self (x i))
  have hsqrt : cfc Real.sqrt (Mᴴ * M) = A := by
    have hbridge : CFC.sqrt (Mᴴ * M) = cfc Real.sqrt (Mᴴ * M) := by
      rw [CFC.sqrt_eq_real_sqrt (Mᴴ * M)
        (Matrix.posSemidef_conjTranspose_mul_self M).nonneg]
      exact cfcₙ_eq_cfc (hf0 := Real.sqrt_zero)
    rw [← hbridge]
    exact CFC.sqrt_unique hAA hA
  unfold traceNorm
  change (cfc Real.sqrt (Mᴴ * M)).trace.re = _
  rw [hsqrt]
  simp [A, Matrix.trace_diagonal, Complex.re_sum]

theorem solution
    (d : ℕ) (hd : 0 < d) (eta lambda : Fin d → ℝ)
    (heta : Learning.IsDistribution eta) (hlambda : Learning.IsDistribution lambda) :
    traceDistance (Matrix.diagonal fun i => (eta i : ℂ))
      (Matrix.diagonal fun i => (lambda i : ℂ)) = tv eta lambda := by
  unfold traceDistance tv
  have heq : (Matrix.diagonal fun i => (eta i : ℂ)) -
      (Matrix.diagonal fun i => (lambda i : ℂ)) =
      Matrix.diagonal (fun i => ((eta i-lambda i : ℝ) : ℂ)) := by
    rw [Matrix.diagonal_sub]
    congr 1
    funext i
    exact (Complex.ofReal_sub _ _).symm
  rw [heq, traceNorm_diagonal]
  ring
