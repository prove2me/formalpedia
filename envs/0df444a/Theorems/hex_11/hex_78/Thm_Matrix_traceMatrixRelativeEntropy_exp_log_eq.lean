-- Prove2me | Theorems.hex_11.hex_78.Thm_Matrix_traceMatrixRelativeEntropy_exp_log_eq
-- name    : Matrix.traceMatrixRelativeEntropy_exp_log_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:21:49.70516+00:00
-- url     : https://prove2.me/theorems/11781e97-bcb6-576f-8a19-e3aaa7b3c361
-- title:
--   Matrix: trace Matrix Relative Entropy exp log eq
-- statement:
--   Relative entropy against `exp (H + log X)` expands to the entropy against `X` minus the
--   linear trace term in `H`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/MatCalc.lean#L1827-L1837
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/MatCalc.lean#L1827-L1837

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

theorem Matrix.traceMatrixRelativeEntropy_exp_log_eq
    {H X A : Matrix n n ℝ} (hH : H.IsHermitian) :
    traceMatrixRelativeEntropy A (exp (H + CFC.log X)) =
      traceMatrixRelativeEntropy A X - trace (A * H) := by sorry
