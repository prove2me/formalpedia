-- Prove2me | solution 1 for Matrix.traceNorm_Hermitian_eq_sum_abs_eigenvalues
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:16.891496+00:00
-- url     : https://prove2.me/submissions/608f43fe-1259-4f86-8bf3-8c39a3a05a63

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo

noncomputable section

section
/-!
Pure-Mathlib compatibility layer replacing the small subset of Physlib/QuantumInfo
declarations used inside internal proofs of `CVQKD`.

No declaration from this module appears in the statements of
`CVQKD.Discrete.Tests.refined_security` or
`CVQKD.Discrete.Tests.radial_covariance_security`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open scoped BigOperators ComplexOrder MatrixOrder RealInnerProductSpace
open Matrix

/-! ### 1. OrderClosedTopology for RCLike under ComplexOrder -/

scoped[ComplexOrder] attribute [instance] RCLike.instOrderClosed

/-! ### 2. Partial traces and rank-one PSD matrices -/

namespace Matrix

variable {X Q I : Type*} [Fintype X] [Fintype Q] [Fintype I]

end Matrix

/-! ### 3. Unbundled MatrixMap and Complete Positivity (for FiniteTwirl) -/

namespace MatrixMap

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

end MatrixMap

/-! ### 4. HermitianMat structure, inner product, order, trace, posPart/negPart -/

namespace HermitianMat

variable {n : Type*} [Fintype n] [DecidableEq n]

end HermitianMat

/-! ### 5. Matrix trace norm and polar-decomposition / Cauchy-Schwarz inequalities -/

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem unitary_conjTranspose_mul_self (U : Matrix.unitaryGroup n ℂ) :
    U.valᴴ * U.val = 1 := U.property.1

private theorem traceNorm_unitary_conj (A : Matrix n n ℂ) (U : Matrix.unitaryGroup n ℂ) :
    traceNorm (U.val * A * U.valᴴ) = traceNorm A := by
  unfold traceNorm
  have hU1 := unitary_conjTranspose_mul_self U
  have hmul : (U.val * A * U.valᴴ)ᴴ * (U.val * A * U.valᴴ) = U.val * (Aᴴ * A) * U.valᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc
      U.val * (Aᴴ * U.valᴴ) * (U.val * A * U.valᴴ) =
          U.val * Aᴴ * (U.valᴴ * U.val) * A * U.valᴴ := by simp only [Matrix.mul_assoc]
      _ = U.val * (Aᴴ * A) * U.valᴴ := by rw [hU1]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [hmul]
  have hA := (Matrix.posSemidef_conjTranspose_mul_self A).nonneg
  have hsqrt : CFC.sqrt (U.val * (Aᴴ * A) * U.valᴴ) = U.val * CFC.sqrt (Aᴴ * A) * U.valᴴ := by
    have h1 : 0 ≤ U.val * (Aᴴ * A) * U.valᴴ :=
      (Matrix.posSemidef_conjTranspose_mul_self A).mul_mul_conjTranspose_same U.val |>.nonneg
    have h2 : 0 ≤ U.val * CFC.sqrt (Aᴴ * A) * U.valᴴ :=
      (CFC.sqrt_nonneg (Aᴴ * A)).posSemidef.mul_mul_conjTranspose_same U.val |>.nonneg
    apply (CFC.sqrt_eq_iff _ _ h1 h2).mpr
    calc
      U.val * CFC.sqrt (Aᴴ * A) * U.valᴴ * (U.val * CFC.sqrt (Aᴴ * A) * U.valᴴ) =
          U.val * CFC.sqrt (Aᴴ * A) * (U.valᴴ * U.val) * CFC.sqrt (Aᴴ * A) * U.valᴴ := by
        simp only [Matrix.mul_assoc]
      _ = U.val * (CFC.sqrt (Aᴴ * A) * CFC.sqrt (Aᴴ * A)) * U.valᴴ := by
        rw [hU1]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = U.val * (Aᴴ * A) * U.valᴴ := by rw [CFC.sqrt_mul_sqrt_self _ hA]
  rw [hsqrt, Matrix.trace_mul_cycle, hU1, Matrix.one_mul]
end Matrix
end

/-!
Pure-Mathlib compatibility layer replacing the small subset of Physlib/QuantumInfo
declarations used inside internal proofs of `CVQKD`.

No declaration from this module appears in the statements of
`CVQKD.Discrete.Tests.refined_security` or
`CVQKD.Discrete.Tests.radial_covariance_security`.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open scoped BigOperators ComplexOrder MatrixOrder RealInnerProductSpace
open Matrix
/-! ### 1. OrderClosedTopology for RCLike under ComplexOrder -/
/-! ### 2. Partial traces and rank-one PSD matrices -/
/-! ### 3. Unbundled MatrixMap and Complete Positivity (for FiniteTwirl) -/
/-! ### 4. HermitianMat structure, inner product, order, trace, posPart/negPart -/
/-! ### 5. Matrix trace norm and polar-decomposition / Cauchy-Schwarz inequalities -/
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem solution {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A.traceNorm = ∑ i, |hA.eigenvalues i| := by
  let U := hA.eigenvectorUnitary
  let D : Matrix n n ℂ := Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))
  have hspec : A = U.val * D * U.valᴴ := by
    simpa [U, D, Function.comp_def, Matrix.star_eq_conjTranspose] using hA.spectral_theorem
  have htn : A.traceNorm = D.traceNorm := by
    rw [hspec, traceNorm_unitary_conj]
  rw [htn]
  unfold traceNorm
  have hD : Dᴴ * D = Matrix.diagonal (fun i => (((hA.eigenvalues i : ℝ) ^ 2 : ℝ) : ℂ)) := by
    simp [D, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, sq, Complex.ofReal_mul]
  have hsqrt : CFC.sqrt (Dᴴ * D) = Matrix.diagonal (fun i => ((|hA.eigenvalues i| : ℝ) : ℂ)) := by
    rw [hD]
    have h1 : 0 ≤ Matrix.diagonal (fun i => (((hA.eigenvalues i : ℝ) ^ 2 : ℝ) : ℂ)) :=
      (Matrix.posSemidef_diagonal_iff.mpr fun i =>
        Complex.nonneg_iff.mpr ⟨sq_nonneg (hA.eigenvalues i),
          by rw [Complex.ofReal_im]⟩).nonneg
    have h2 : 0 ≤ Matrix.diagonal (fun i => ((|hA.eigenvalues i| : ℝ) : ℂ)) :=
      (Matrix.posSemidef_diagonal_iff.mpr fun i =>
        Complex.nonneg_iff.mpr ⟨abs_nonneg (hA.eigenvalues i), by simp⟩).nonneg
    apply (CFC.sqrt_eq_iff _ _ h1 h2).mpr
    simp only [Matrix.diagonal_mul_diagonal]
    congr 1; ext i
    rw [← Complex.ofReal_mul]
    congr 1
    rw [← sq, sq_abs]
  rw [hsqrt, Matrix.trace_diagonal]
  simp
