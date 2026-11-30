-- Prove2me | Theorems.hex_30.hex_18.Thm_Matrix_leftRightDenominatorMatrix_conjStarAlgAut_mulVec_vec
-- name    : Matrix.leftRightDenominatorMatrix_conjStarAlgAut_mulVec_vec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:23:19.070937+00:00
-- url     : https://prove2.me/theorems/3018314a-5b76-4102-9ef6-66445ef22caa
-- title:
--   Matrix: left Right Denominator Matrix conj Star Alg Aut mul Vec vec
-- statement:
--   The Matrix construction uses the left Right Denominator Matrix conj Star Alg Aut mul Vec vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/MatCalc.lean#L720-L739
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/MatCalc.lean#L720-L739

import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Definitions.hex_36.hex_b1.Def_SLT_MatrixInfra_MatCalc
set_option autoImplicit false
open scoped BigOperators ComplexOrder Kronecker MatrixOrder Matrix.Norms.L2Operator Topology
open MeasureTheory
open NormedSpace
open Module
open Filter
noncomputable section
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem Matrix.leftRightDenominatorMatrix_conjStarAlgAut_mulVec_vec
    (U : unitaryGroup n ℝ) (A B X : Matrix n n ℝ) (t : ℝ) :
    leftRightDenominatorMatrix
        (Unitary.conjStarAlgAut ℝ _ U A) (Unitary.conjStarAlgAut ℝ _ U B) t *ᵥ
      vec (Unitary.conjStarAlgAut ℝ _ U X) =
        vec (Unitary.conjStarAlgAut ℝ _ U (A * X + t • (X * B))) := by sorry
