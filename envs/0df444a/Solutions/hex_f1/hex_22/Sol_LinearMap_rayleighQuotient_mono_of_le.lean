-- Prove2me | solution 1 for LinearMap.rayleighQuotient_mono_of_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:47:03.692955+00:00
-- url     : https://prove2.me/submissions/059a9b43-5271-4618-98c5-8cb02523b56b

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
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
attribute [local simp] Matrix.singularValues_toEuclideanLin



set_option autoImplicit false
open scoped BigOperators ComplexOrder Kronecker MatrixOrder Matrix.Norms.L2Operator Topology
open MeasureTheory
open NormedSpace
open Module
open Filter
noncomputable section
open LinearMap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace LinearMap
theorem _root_.solution {A B : E →ₗ[ℝ] E} (hAB : A ≤ B) {x : E}
    (hx : x ≠ 0) :
    rayleighQuotient A x ≤ rayleighQuotient B x := by
  have hpos : (B - A).IsPositive := (LinearMap.le_def A B).mp hAB
  have hinner : 0 ≤ inner ℝ ((B - A) x) x := hpos.inner_nonneg_left x
  have hden : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  unfold rayleighQuotient
  refine div_le_div_of_nonneg_right ?_ hden.le
  have hadd : inner ℝ (B x) x = inner ℝ (A x) x + inner ℝ ((B - A) x) x := by
    rw [show B x = A x + (B - A) x by simp]
    rw [inner_add_left]
  rw [hadd]
  exact le_add_of_nonneg_right hinner
end LinearMap
