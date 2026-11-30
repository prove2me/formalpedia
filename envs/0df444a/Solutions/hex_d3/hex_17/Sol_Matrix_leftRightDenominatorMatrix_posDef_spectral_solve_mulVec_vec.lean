-- Prove2me | solution 1 for Matrix.leftRightDenominatorMatrix_posDef_spectral_solve_mulVec_vec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:51:00.775148+00:00
-- url     : https://prove2.me/submissions/5bb7848d-7afc-4134-9aa0-722b88494bfb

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
import Theorems.hex_6e.hex_f4.Thm_Matrix_leftRightDenominatorMatrix_twoSidedUnitary_diagonal_solve_mulVec_vec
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
    leftRightDenominatorMatrix A B t *ᵥ
      vec ((U : Matrix n n ℝ) * W * star (V : Matrix n n ℝ)) =
        vec (A - B) := by
  intro U V d e Y W
  have hspecA : A = Unitary.conjStarAlgAut ℝ _ U (diagonal d) := by
    simpa [U, d] using hA.isHermitian.spectral_theorem
  have hspecB : B = Unitary.conjStarAlgAut ℝ _ V (diagonal e) := by
    simpa [V, e] using hB.isHermitian.spectral_theorem
  calc
    leftRightDenominatorMatrix A B t *ᵥ
        vec ((U : Matrix n n ℝ) * W * star (V : Matrix n n ℝ)) =
      leftRightDenominatorMatrix
          (Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) U (diagonal d))
          (Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) V (diagonal e)) t *ᵥ
        vec ((U : Matrix n n ℝ) * W * star (V : Matrix n n ℝ)) := by
          rw [hspecA, hspecB]
    _ =
          vec ((U : Matrix n n ℝ) * Y * star (V : Matrix n n ℝ)) := by
      exact leftRightDenominatorMatrix_twoSidedUnitary_diagonal_solve_mulVec_vec
        U V (fun i => by simpa [d, U] using hA.eigenvalues_pos i)
          (fun i => by simpa [e, V] using hB.eigenvalues_pos i) ht Y
    _ = vec (A - B) := by
      apply congr_arg Matrix.vec
      rw [show Y = star (U : Matrix n n ℝ) * (A - B) * (V : Matrix n n ℝ) from rfl]
      rw [Matrix.mul_assoc (star (U : Matrix n n ℝ)) (A - B) (V : Matrix n n ℝ)]
      rw [← Matrix.mul_assoc (U : Matrix n n ℝ) (star (U : Matrix n n ℝ))
        ((A - B) * (V : Matrix n n ℝ))]
      rw [show (U : Matrix n n ℝ) * star (U : Matrix n n ℝ) = 1 from
        Unitary.coe_mul_star_self U]
      simp [Matrix.mul_assoc]
end Matrix
