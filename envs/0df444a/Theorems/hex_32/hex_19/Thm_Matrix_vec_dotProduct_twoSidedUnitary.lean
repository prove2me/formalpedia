-- Prove2me | Theorems.hex_32.hex_19.Thm_Matrix_vec_dotProduct_twoSidedUnitary
-- name    : Matrix.vec_dotProduct_twoSidedUnitary
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:23:23.824393+00:00
-- url     : https://prove2.me/theorems/32191864-d071-57d8-85e8-026db7c0ea58
-- title:
--   Matrix: vec dot Product two Sided Unitary
-- statement:
--   The Matrix construction uses the vec dot Product two Sided Unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/MatCalc.lean#L898-L911
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/MatCalc.lean#L898-L911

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

theorem Matrix.vec_dotProduct_twoSidedUnitary
    (U V : unitaryGroup n ℝ) (X W : Matrix n n ℝ) :
    vec X ⬝ᵥ vec ((U : Matrix n n ℝ) * W * star (V : Matrix n n ℝ)) =
      vec (star (U : Matrix n n ℝ) * X * (V : Matrix n n ℝ)) ⬝ᵥ vec W := by sorry
