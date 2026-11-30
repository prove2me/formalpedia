-- Prove2me | solution 1 for SYK.MatrixAnalysis.conjDiag_add_const
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:34:08.836676+00:00
-- url     : https://prove2.me/submissions/220254e6-32b3-4bbb-9de3-33388ea8efce

module
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Definitions.hex_d3.hex_2c.Def_SYK_Analysis_Matrix_SingularValues
public import Definitions.hex_82.hex_a8.Def_SYK_Analysis_Matrix_TraceExponential
public import Theorems.hex_16.hex_28.Thm_SYK_MatrixAnalysis_normalizedTraceCLM_apply
public import Theorems.hex_6d.hex_75.Thm_SYK_MatrixAnalysis_normalizedTrace_one
attribute [local simp] SYK.MatrixAnalysis.normalizedTraceCLM_apply
attribute [local simp] SYK.MatrixAnalysis.normalizedTrace_one

set_option autoImplicit true
@[expose] public section
public section
set_option autoImplicit false
noncomputable section
open scoped BigOperators InnerProductSpace
open scoped Matrix.Norms.L2Operator
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator
open MeasureTheory
open SYK SYK.MatrixAnalysis
variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
open scoped Nat
namespace SYK.MatrixAnalysis
theorem _root_.solution (H : Matrix n n 𝕜) (hH : H.IsHermitian) (c : ℝ) :
    conjDiag H hH (fun j => hH.eigenvalues j + c) = H + ((c : ℝ) : 𝕜) • (1 : Matrix n n 𝕜) := by
  conv_rhs => rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply]
  unfold conjDiag
  have hdiag : Matrix.diagonal (fun j => ((hH.eigenvalues j + c : ℝ) : 𝕜)) =
      Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) + ((c : ℝ) : 𝕜) • (1 : Matrix n n 𝕜) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq,
        Matrix.one_apply_eq, smul_eq_mul, mul_one, Function.comp_apply, RCLike.ofReal_add]
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  have hUU : (↑hH.eigenvectorUnitary : Matrix n n 𝕜) *
      star (↑hH.eigenvectorUnitary : Matrix n n 𝕜) = 1 := by
    simp
  rw [hdiag, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    hUU]
end SYK.MatrixAnalysis
