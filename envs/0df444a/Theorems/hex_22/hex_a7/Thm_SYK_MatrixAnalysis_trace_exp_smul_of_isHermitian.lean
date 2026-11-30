-- Prove2me | Theorems.hex_22.hex_a7.Thm_SYK_MatrixAnalysis_trace_exp_smul_of_isHermitian
-- name    : SYK.MatrixAnalysis.trace_exp_smul_of_isHermitian
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:31:57.474477+00:00
-- url     : https://prove2.me/theorems/22a79360-a30c-5d92-81e9-e7c4b992b6a1
-- title:
--   Matrix Analysis: trace exp smul of is Hermitian
-- statement:
--   The trace of a Hermitian matrix exponential as a sum over real eigenvalues.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Analysis/Matrix/TraceExponential.lean#L281-L303
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Analysis/Matrix/TraceExponential.lean#L281-L303

module
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Definitions.hex_d3.hex_2c.Def_SYK_Analysis_Matrix_SingularValues
public import Definitions.hex_82.hex_a8.Def_SYK_Analysis_Matrix_TraceExponential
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

theorem SYK.MatrixAnalysis.trace_exp_smul_of_isHermitian (H : Matrix n n 𝕜)
    (hH : H.IsHermitian) (β : ℝ) :
    (NormedSpace.exp (β • H)).trace =
      ∑ j, (Real.exp (β * hH.eigenvalues j) : 𝕜) := by sorry
