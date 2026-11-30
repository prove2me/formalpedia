-- Prove2me | solution 1 for Matrix.leftRightRelativeEntropyIntegrand_posDef_spectral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:52:16.588852+00:00
-- url     : https://prove2.me/submissions/0f91aa20-d182-4401-b516-a3fb228f844b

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
import Theorems.hex_94.hex_cb.Thm_Matrix_traceRightMulLinearMap_apply
import Theorems.hex_f4.hex_c3.Thm_Matrix_matrixEntryContinuousLinearMap_apply
import Theorems.hex_cf.hex_69.Thm_Matrix_leftRightDenominatorMatrix_posDef_inv_mulVec_spectral_solve
import Theorems.hex_32.hex_19.Thm_Matrix_vec_dotProduct_twoSidedUnitary
import Theorems.hex_74.hex_d2.Thm_Matrix_leftRightRelativeEntropyIntegrand_eq_quadratic
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
attribute [local simp] Matrix.singularValues_toEuclideanLin


attribute [local simp] Matrix.traceRightMulLinearMap_apply
attribute [local simp] Matrix.matrixEntryContinuousLinearMap_apply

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
namespace Matrix
theorem _root_.solution
    {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef)
    {t : ℝ} (ht : 0 ≤ t) :
    let U := hA.isHermitian.eigenvectorUnitary
    let V := hB.isHermitian.eigenvectorUnitary
    let d := hA.isHermitian.eigenvalues
    let e := hB.isHermitian.eigenvalues
    let Y : Matrix n n ℝ := star (U : Matrix n n ℝ) * (A - B) * (V : Matrix n n ℝ)
    leftRightRelativeEntropyIntegrand t A B =
      ∑ i, ∑ j, (Y i j) ^ 2 / (d i + t * e j) := by
  intro U V d e Y
  let W : Matrix n n ℝ := fun i j => Y i j / (d i + t * e j)
  rw [leftRightRelativeEntropyIntegrand_eq_quadratic]
  rw [leftRightDenominatorMatrix_posDef_inv_mulVec_spectral_solve hA hB ht]
  change vec (A - B) ⬝ᵥ vec ((U : Matrix n n ℝ) * W * star (V : Matrix n n ℝ)) =
    ∑ i, ∑ j, (Y i j) ^ 2 / (d i + t * e j)
  rw [vec_dotProduct_twoSidedUnitary U V (A - B) W]
  have hY : star (U : Matrix n n ℝ) * (A - B) * (V : Matrix n n ℝ) = Y := rfl
  rw [hY]
  simp [dotProduct, Matrix.vec, W, pow_two, div_eq_mul_inv, Fintype.sum_prod_type, mul_assoc]
  rw [Finset.sum_comm]
end Matrix
