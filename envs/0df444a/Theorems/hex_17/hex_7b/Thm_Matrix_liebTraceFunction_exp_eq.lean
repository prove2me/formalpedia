-- Prove2me | Theorems.hex_17.hex_7b.Thm_Matrix_liebTraceFunction_exp_eq
-- name    : Matrix.liebTraceFunction_exp_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:26:17.27188+00:00
-- url     : https://prove2.me/theorems/177b802e-f20e-5f87-a73b-5c159145a088
-- title:
--   Matrix: lieb Trace Function exp eq
-- statement:
--   For Hermitian `Z`, the Lieb trace function at `exp Z` reduces to the trace exponential expression
--   appearing before Jensen in HDP Lemma 5.4.9.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/MatCalc.lean#L1890-L1894
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/MatCalc.lean#L1890-L1894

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

theorem Matrix.liebTraceFunction_exp_eq (H : Matrix n n ℝ) {Z : Matrix n n ℝ}
    (hZ : Z.IsHermitian) :
    liebTraceFunction H (exp Z) = trace (exp (H + Z)) := by sorry
