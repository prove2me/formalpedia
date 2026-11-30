-- Prove2me | solution 1 for Matrix.loewner_functionalCalculus_order_hdp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:38:12.207698+00:00
-- url     : https://prove2.me/submissions/ed2dff62-b5ba-4f80-b430-ad227167b364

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
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
namespace Matrix
theorem _root_.solution
    {X : Matrix n n ℝ} (hX : X.IsHermitian) {f g : ℝ → ℝ} {a : ℝ}
    (ha : 0 ≤ a) (hfg : ∀ x : ℝ, |x| ≤ a → f x ≤ g x) (hXnorm : ‖X‖ ≤ a) :
    hX.cfc f ≤ hX.cfc g := by
  rw [← hX.cfc_eq f, ← hX.cfc_eq g]
  have hfcont : ContinuousOn f (spectrum ℝ X) := by
    rw [continuousOn_iff_continuous_restrict]
    fun_prop
  have hgcont : ContinuousOn g (spectrum ℝ X) := by
    rw [continuousOn_iff_continuous_restrict]
    fun_prop
  refine (cfc_le_iff f g X (ha := (show IsSelfAdjoint X from hX))
    (hf := hfcont) (hg := hgcont)).mpr ?_
  intro x hx
  have hone : ‖(1 : Matrix n n ℝ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    change ‖(fun _ : n => (1 : ℝ))‖ ≤ 1
    simpa using (pi_norm_const_le (ι := n) (1 : ℝ))
  have hxnorm : ‖x‖ ≤ a := by
    refine (le_max_left ‖x‖ 0).trans ?_
    rw [max_le_iff]
    constructor
    · calc
        ‖x‖ ≤ ‖X‖ * ‖(1 : Matrix n n ℝ)‖ := spectrum.norm_le_norm_mul_of_mem hx
        _ ≤ ‖X‖ * 1 := mul_le_mul_of_nonneg_left hone (norm_nonneg X)
        _ = ‖X‖ := by rw [mul_one]
        _ ≤ a := hXnorm
    · exact ha
  exact hfg x (by simpa [Real.norm_eq_abs] using hxnorm)
end Matrix
