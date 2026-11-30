-- Prove2me | Theorems.hex_24.hex_37.Thm_SYK_MatrixAnalysis_exp_add_smul_one
-- name    : SYK.MatrixAnalysis.exp_add_smul_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:34:15.640137+00:00
-- url     : https://prove2.me/theorems/24378e68-4999-5d80-91a0-74a9f2bc6aba
-- title:
--   Matrix Analysis: exp add smul one
-- statement:
--   The Matrix Analysis construction uses the exp add smul one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Analysis/Matrix/TraceExponential.lean#L769-L785
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Analysis/Matrix/TraceExponential.lean#L769-L785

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
open scoped Nat

theorem SYK.MatrixAnalysis.exp_add_smul_one (X : Matrix n n 𝕜) (c : ℝ) :
    NormedSpace.exp (X + ((c : ℝ) : 𝕜) • (1 : Matrix n n 𝕜)) =
      ((Real.exp c : ℝ) : 𝕜) • NormedSpace.exp X := by sorry
