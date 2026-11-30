-- Prove2me | solution 1 for RMT.one_add_le_exp_of_posSemidef
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:02:53.247584+00:00
-- url     : https://prove2.me/submissions/9fe88dc6-b37c-4731-a043-fbc78be969a3

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
import Theorems.hex_d2.hex_1e.Thm_Matrix_loewner_functionalCalculus_order_hdp
import Theorems.hex_f4.hex_c3.Thm_Matrix_matrixEntryContinuousLinearMap_apply
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
import Theorems.hex_94.hex_cb.Thm_Matrix_traceRightMulLinearMap_apply
attribute [local simp] Matrix.matrixEntryContinuousLinearMap_apply
attribute [local simp] Matrix.singularValues_toEuclideanLin
attribute [local simp] Matrix.traceRightMulLinearMap_apply



set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_71
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_72
omit [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) :
    1 + A ≤ NormedSpace.exp A := by
  have hscalar : ∀ x : ℝ, |x| ≤ ‖A‖ → 1 + x ≤ Real.exp x := by
    intro x _
    simpa [add_comm] using Real.add_one_le_exp x
  have hcfc :
      hA.1.cfc (fun x : ℝ => 1 + x) ≤ hA.1.cfc Real.exp :=
    Matrix.loewner_functionalCalculus_order_hdp hA.1 (norm_nonneg A) hscalar le_rfl
  have hleft :
      hA.1.cfc (fun x : ℝ => 1 + x) = 1 + A := by
    rw [← hA.1.cfc_eq (fun x : ℝ => 1 + x)]
    rw [cfc_const_add (1 : ℝ) (fun x : ℝ => x) A]
    rw [cfc_id' ℝ A]
    simp
  have hright :
      hA.1.cfc Real.exp = NormedSpace.exp A := by
    rw [← hA.1.cfc_eq Real.exp]
    exact CFC.real_exp_eq_normedSpace_exp (a := A)
      (ha := (show IsSelfAdjoint A from hA.1))
  simpa [hleft, hright] using hcfc
end RMT
