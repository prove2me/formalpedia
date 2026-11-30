-- Prove2me | Theorems.hex_04.hex_53.Thm_Matrix_traceRightMulLinearMap_mono_of_posSemidef
-- name    : Matrix.traceRightMulLinearMap_mono_of_posSemidef
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:23:03.773912+00:00
-- url     : https://prove2.me/theorems/04536440-789e-51c8-ac6c-c21245fc6ea5
-- title:
--   Matrix: trace Right Mul Linear Map mono of pos Semidef
-- statement:
--   For positive-semidefinite `X`, the functional `Y ↦ tr(XY)` is Loewner-monotone in `Y`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/MatCalc.lean#L513-L522
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/MatCalc.lean#L513-L522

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

theorem Matrix.traceRightMulLinearMap_mono_of_posSemidef {X Y Z : Matrix n n ℝ}
    (hX : X.PosSemidef) (hYZ : Y ≤ Z) :
    traceRightMulLinearMap Y X ≤ traceRightMulLinearMap Z X := by sorry
