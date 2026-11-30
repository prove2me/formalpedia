-- Prove2me | solution 1 for Matrix.liebTraceFunction_gibbs_upper_of_klein
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:51:06.445456+00:00
-- url     : https://prove2.me/submissions/0cb317dc-5efa-451f-b2be-e1da2e3a388b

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
import Theorems.hex_78.hex_f7.Thm_Matrix_exp_posDef_of_isHermitian
import Theorems.hex_11.hex_78.Thm_Matrix_traceMatrixRelativeEntropy_exp_log_eq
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
    (hklein : ∀ ⦃A B : Matrix n n ℝ⦄, A.PosDef → B.PosDef →
      trace (A - B) ≤ traceMatrixRelativeEntropy A B)
    {H X A : Matrix n n ℝ} (hH : H.IsHermitian) (hA : A.PosDef) :
    trace (A * H) + trace A - traceMatrixRelativeEntropy A X ≤
      liebTraceFunction H X := by
  let B : Matrix n n ℝ := exp (H + CFC.log X)
  have hlogX : (CFC.log X).IsHermitian :=
    (show IsSelfAdjoint (CFC.log X) from IsSelfAdjoint.log).isHermitian
  have hB : B.PosDef := by
    exact exp_posDef_of_isHermitian (hH.add hlogX)
  have hklein_B : trace (A - B) ≤ traceMatrixRelativeEntropy A B :=
    hklein hA hB
  have hD :
      traceMatrixRelativeEntropy A B =
        traceMatrixRelativeEntropy A X - trace (A * H) := by
    simpa [B] using
      traceMatrixRelativeEntropy_exp_log_eq (H := H) (X := X) (A := A) hH
  have htrace_sub : trace (A - B) = trace A - trace B := trace_sub A B
  have htraceB : trace B = liebTraceFunction H X := rfl
  rw [hD, htrace_sub, htraceB] at hklein_B
  linarith
end Matrix
