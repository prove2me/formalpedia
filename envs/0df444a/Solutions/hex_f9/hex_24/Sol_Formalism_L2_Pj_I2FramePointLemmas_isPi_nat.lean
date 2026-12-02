-- Prove2me | solution 1 for Formalism.L2.Pj.I2FramePointLemmas.isPi_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T12:46:35.797776+00:00
-- url     : https://prove2.me/submissions/c81d4b67-57e6-4eac-81da-b5adfe140e0f

import Definitions.hex_d2.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyHolds
import Definitions.hex_0d.hex_06.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ContDiffOfDifferentiableFd
import Definitions.hex_00.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_Taylor
import Definitions.hex_a0.hex_1f.Def_Formalism_LocalToGlobal_ProjectiveLattices_ContDiffAtOfDiff
import Theorems.hex_d6.hex_98.Thm_Formalism_L2_Pj_I2FramePointLemmas_eps_natSmul
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_25.hex_6f.Thm_ReciprocityTheory_ChartRestriction_G_I2_soPsi_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.soPsi_apply



set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj Formalism.L2.Pj.I2FramePointLemmas
open ReciprocityTheory.ChartRestriction.G.I2 ReciprocityTheory.ChartRestriction.G.PullbackSections NumberField
open scoped ContDiff
variable {E : Type} [Field E] [NumberField E]
namespace Formalism.L2.Pj.I2FramePointLemmas
theorem _root_.solution (X : PT E) (M : ℕ) : IsPi X (M ^ 2) ((M : ℂ) • LinearMap.id) := by
  refine ⟨fun α v => ?_, fun x hx => ?_, fun v w => ?_, fun x hx => ?_⟩
  · simp only [LinearMap.smul_apply, LinearMap.id_apply]
    ext i
    simp [act]
    ring
  · simp only [LinearMap.smul_apply, LinearMap.id_apply]
    rw [Nat.cast_smul_eq_nsmul]
    exact nsmul_mem hx M
  · simp only [LinearMap.smul_apply, LinearMap.id_apply]
    unfold Hf
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
    ring
  · simp only [LinearMap.smul_apply, LinearMap.id_apply]
    have h := eps_natSmul X hx M
    have h2 : (X.eps x : ℝ) ^ M = (X.eps x : ℝ) ^ (M ^ 2) := by
      rcases X.eps_pm x hx with h1 | h1
      · simp [h1]
      · rw [h1]
        push_cast
        rw [sq, pow_mul]
        rcases neg_one_pow_eq_or ℝ M with h3 | h3 <;> simp [h3]
    exact_mod_cast h.trans h2
end Formalism.L2.Pj.I2FramePointLemmas
