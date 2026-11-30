-- Prove2me | Theorems.hex_25.hex_79.Thm_Matrix_leftRightRelativeEntropyIntegrand_jointConvex
-- name    : Matrix.leftRightRelativeEntropyIntegrand_jointConvex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:23:43.767603+00:00
-- url     : https://prove2.me/theorems/2579aaf7-9f68-4df0-b8c5-9aa6d790ea01
-- title:
--   Matrix: left Right Relative Entropy Integrand joint Convex
-- statement:
--   Joint convexity of the operator-level relative-entropy integrand represented by the inverse of
--   `X ↦ A * X + t • (X * B)`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/MatCalc.lean#L1066-L1113
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/MatCalc.lean#L1066-L1113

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

theorem Matrix.leftRightRelativeEntropyIntegrand_jointConvex
    {A₁ A₂ B₁ B₂ : Matrix n n ℝ}
    (hA₁ : A₁.PosDef) (hA₂ : A₂.PosDef)
    (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef)
    {t : ℝ} (ht : 0 ≤ t)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    leftRightRelativeEntropyIntegrand t
        (a • A₁ + b • A₂) (a • B₁ + b • B₂) ≤
      a * leftRightRelativeEntropyIntegrand t A₁ B₁ +
        b * leftRightRelativeEntropyIntegrand t A₂ B₂ := by sorry
