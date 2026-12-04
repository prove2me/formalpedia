-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.descend_archLift_mul_borelGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T08:50:22.185485+00:00
-- url     : https://prove2.me/submissions/cef20aee-801c-4e8c-a49e-9045b7ba8f88

import Mathlib
import Definitions.hex_89.hex_8e.Def_GroundTheory_AutomorphicForms_GL2Classical_TranslateSpanLeCuspForms
import Definitions.hex_71.hex_3f.Def_GroundTheory_AutomorphicForms_GL2Classical_Automorphic
import Definitions.hex_b1.hex_27.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenQExpansion
import Definitions.hex_66.hex_ce.Def_GroundTheory_AutomorphicForms_GL2Classical_CuspFormsFiniteDim
import Definitions.hex_58.hex_30.Def_GroundTheory_AutomorphicForms_GL2Classical_UnitaryEigenSpan
import Definitions.hex_d1.hex_25.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDecay
import Definitions.hex_e5.hex_61.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslates
import Theorems.hex_74.hex_7b.Thm_GroundTheory_Automorphic_GL2Classical_borelGL_smul_I
import Theorems.hex_ef.hex_eb.Thm_GroundTheory_Automorphic_GL2Classical_denom_borelGL
import Theorems.hex_7d.hex_47.Thm_GroundTheory_Automorphic_GL2Classical_det_borelGL
import Theorems.hex_4b.hex_ac.Thm_GroundTheory_Automorphic_GL2Classical_det_borelGL_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix CongruenceSubgroup ModularForm Complex Filter
open UpperHalfPlane hiding I I_re I_im
open scoped MatrixGroups ModularForm Real InnerProductSpace Manifold NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
set_option linter.unusedSectionVars false
variable {N : ℕ} [NeZero N] {k : ℤ}
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution (f : ℍ → ℂ) {β : GL (Fin 2) ℝ} (hβ : 0 < β.det.val) (z : ℍ) :
    (Real.sqrt z.im : ℂ) ^ (-k) * archLift k f (β * borelGL z) =
      ((Real.sqrt β.det.val : ℂ) ^ k * (((β.det.val : ℝ) : ℂ) ^ (k - 1))⁻¹) * (f ∣[k] β) z := by
  have hy := z.im_pos
  rw [archLift, map_mul, Units.val_mul, det_borelGL, mul_smul, borelGL_smul_I,
    denom_mul_of_det_pos _ (det_borelGL_pos z), borelGL_smul_I, denom_borelGL, mul_one,
    Real.sqrt_mul hβ.le, slash_apply, σ_of_det_pos hβ, abs_of_pos hβ]
  have hs : (Real.sqrt z.im : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hy).ne'
  have hd : ((β.det.val : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
  have e1 : (Real.sqrt z.im : ℂ) ^ (-k) * (Real.sqrt z.im : ℂ) ^ k = 1 := by
    rw [← zpow_add₀ hs, neg_add_cancel, zpow_zero]
  have e2 : (((β.det.val : ℝ) : ℂ) ^ (k - 1))⁻¹ * ((β.det.val : ℝ) : ℂ) ^ (k - 1) = 1 :=
    inv_mul_cancel₀ (zpow_ne_zero _ hd)
  push_cast
  rw [mul_zpow]
  set A := (Real.sqrt β.det.val : ℂ) ^ k * f (β • z) * denom β (z : ℂ) ^ (-k)
  linear_combination A * e1 - A * e2
end GroundTheory.Automorphic.GL2Classical
