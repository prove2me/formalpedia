-- Prove2me | Theorems.hex_04.hex_19.Thm_Matrix_integral_leftRightRelativeEntropyIntegrand_posDef_spectral_overlap_density
-- name    : Matrix.integral_leftRightRelativeEntropyIntegrand_posDef_spectral_overlap_density
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:23:46.208534+00:00
-- url     : https://prove2.me/theorems/0419f23b-faa0-57de-844b-5d31c017227c
-- title:
--   Matrix: integral left Right Relative Entropy Integrand pos Def spectral overlap density
-- statement:
--   The Matrix construction uses the integral left Right Relative Entropy Integrand pos Def spectral overlap density property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/MatCalc.lean#L1395-L1464
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/MatCalc.lean#L1395-L1464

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

theorem Matrix.integral_leftRightRelativeEntropyIntegrand_posDef_spectral_overlap_density
    {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    let U := hA.isHermitian.eigenvectorUnitary
    let V := hB.isHermitian.eigenvectorUnitary
    let d := hA.isHermitian.eigenvalues
    let e := hB.isHermitian.eigenvalues
    let C : Matrix n n ℝ := star (U : Matrix n n ℝ) * (V : Matrix n n ℝ)
    ∫ t in Set.Ioi (0 : ℝ),
        (t / (1 + t) ^ 2) * leftRightRelativeEntropyIntegrand t A B =
      ∑ i, ∑ j,
        (C i j) ^ 2 * (d i * (Real.log (d i) - Real.log (e j)) - (d i - e j)) := by sorry
