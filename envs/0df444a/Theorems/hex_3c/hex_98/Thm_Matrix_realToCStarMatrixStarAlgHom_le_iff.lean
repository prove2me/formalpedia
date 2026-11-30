-- Prove2me | Theorems.hex_3c.hex_98.Thm_Matrix_realToCStarMatrixStarAlgHom_le_iff
-- name    : Matrix.realToCStarMatrixStarAlgHom_le_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:22:01.991054+00:00
-- url     : https://prove2.me/theorems/3c988595-15c7-555e-bcdb-b10a01972c85
-- title:
--   Matrix: real To CStar Matrix Star Alg Hom le iff
-- statement:
--   The real-to-`CStarMatrix` inclusion reflects and preserves the Loewner order.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/MatCalc.lean#L169-L181
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/MatCalc.lean#L169-L181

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

theorem Matrix.realToCStarMatrixStarAlgHom_le_iff {A B : Matrix n n ℝ} :
    realMatrixToCStarMatrixStarAlgHom (n := n) A ≤
      realMatrixToCStarMatrixStarAlgHom (n := n) B ↔ A ≤ B := by sorry
