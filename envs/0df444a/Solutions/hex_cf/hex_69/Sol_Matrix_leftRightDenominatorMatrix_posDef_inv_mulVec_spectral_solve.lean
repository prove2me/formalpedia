-- Prove2me | solution 1 for Matrix.leftRightDenominatorMatrix_posDef_inv_mulVec_spectral_solve
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:51:37.057321+00:00
-- url     : https://prove2.me/submissions/5f114c6a-a77e-4dd1-820e-401bd8c38bf4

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
import Theorems.hex_c0.hex_57.Thm_Matrix_leftRightDenominatorMatrix_posDef
import Theorems.hex_d3.hex_17.Thm_Matrix_leftRightDenominatorMatrix_posDef_spectral_solve_mulVec_vec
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
    let W : Matrix n n ℝ := fun i j => Y i j / (d i + t * e j)
    (leftRightDenominatorMatrix A B t)⁻¹ *ᵥ vec (A - B) =
      vec ((U : Matrix n n ℝ) * W * star (V : Matrix n n ℝ)) := by
  intro U V d e Y W
  let D : Matrix (n × n) (n × n) ℝ := leftRightDenominatorMatrix A B t
  let z : n × n → ℝ := vec ((U : Matrix n n ℝ) * W * star (V : Matrix n n ℝ))
  have hsolve : D *ᵥ z = vec (A - B) := by
    simpa [D, z, U, V, d, e, Y, W] using
      leftRightDenominatorMatrix_posDef_spectral_solve_mulVec_vec hA hB ht
  have hD_pos : D.PosDef := by
    simpa [D] using leftRightDenominatorMatrix_posDef hA hB ht
  have hdet : IsUnit D.det := by
    exact (ne_of_gt hD_pos.det_pos).isUnit
  calc
    D⁻¹ *ᵥ vec (A - B) = D⁻¹ *ᵥ (D *ᵥ z) := by
      rw [hsolve]
    _ = (D⁻¹ * D) *ᵥ z := by
      rw [Matrix.mulVec_mulVec]
    _ = z := by
      rw [Matrix.nonsing_inv_mul D hdet, Matrix.one_mulVec]
end Matrix
