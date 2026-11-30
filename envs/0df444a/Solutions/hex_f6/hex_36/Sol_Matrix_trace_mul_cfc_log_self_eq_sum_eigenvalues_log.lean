-- Prove2me | solution 1 for Matrix.trace_mul_cfc_log_self_eq_sum_eigenvalues_log
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:50:56.995164+00:00
-- url     : https://prove2.me/submissions/ea5333de-c0c0-4a57-87d7-3ba9a76c5639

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
import Theorems.hex_c2.hex_77.Thm_Matrix_cfc_log_eq_spectral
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
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    trace (A * CFC.log A) =
      ∑ i, hA.eigenvalues i * Real.log (hA.eigenvalues i) := by
  let U := hA.eigenvectorUnitary
  let e := hA.eigenvalues
  let D : Matrix n n ℝ := diagonal e
  let L : Matrix n n ℝ := diagonal (fun i => Real.log (e i))
  have hspec : A = Unitary.conjStarAlgAut ℝ _ U D := by
    simpa [U, e, D] using hA.spectral_theorem
  have hlog : CFC.log A = Unitary.conjStarAlgAut ℝ _ U L := by
    simpa [U, e, L] using cfc_log_eq_spectral hA
  calc
    trace (A * CFC.log A) =
        trace ((Unitary.conjStarAlgAut ℝ _ U D) *
          (Unitary.conjStarAlgAut ℝ _ U L)) := by
      rw [hlog, hspec]
    _ = trace (Unitary.conjStarAlgAut ℝ _ U (D * L)) := by
      rw [← map_mul]
    _ = trace (D * L) := by
      simp [Unitary.conjStarAlgAut_apply, Matrix.mul_assoc]
      rw [trace_mul_comm (U : Matrix n n ℝ) (D * (L * star (U : Matrix n n ℝ)))]
      simp [Matrix.mul_assoc]
    _ = ∑ i, hA.eigenvalues i * Real.log (hA.eigenvalues i) := by
      simp [D, L, e, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
end Matrix
