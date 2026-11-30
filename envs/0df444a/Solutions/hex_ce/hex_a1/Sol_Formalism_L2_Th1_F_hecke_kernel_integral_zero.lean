-- Prove2me | solution 1 for Formalism.L2.Th1.F.hecke_kernel_integral_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:07:17.266776+00:00
-- url     : https://prove2.me/submissions/33086a25-5c0f-4371-aa89-9cadda11f212

import Definitions.hex_10.hex_b3.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_HkRowIntegral
import Definitions.hex_4a.hex_37.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_HeckeKernelIntegralValue
import Theorems.hex_12.hex_87.Thm_Formalism_L2_Th1_F_Hk1_row
import Theorems.hex_8a.hex_6b.Thm_Formalism_L2_Th1_F_Hk1_tendsto_neg_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open MeasureTheory Filter Topology
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.F
namespace Formalism.L2.Th1.F
theorem _root_.solution : HkIntZero := by
  intro τ n hτ hn
  have hI := (Hk1.row τ 0 n hτ le_rfl hn).1
  have hne : ∀ x : ℝ, (x : ℂ) + (n : ℂ) * τ ≠ 0 := by
    intro x h
    have h' := congrArg Complex.im h
    simp at h'
    rcases h' with h' | h'
    · exact hn h'
    · exact hτ h'
  have e : (fun x : ℝ => hk 0 ((x : ℂ) + (n : ℂ) * τ))
      = fun x : ℝ => (((x : ℂ) + (n : ℂ) * τ) ^ 2)⁻¹ := by
    funext x; simp [hk]
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => -((x : ℂ) + (n : ℂ) * τ)⁻¹)
      ((((x : ℂ) + (n : ℂ) * τ) ^ 2)⁻¹) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) + (n : ℂ) * τ) 1 x :=
      (Complex.ofRealCLM.hasDerivAt (x := x)).add_const _
    have h2 := (h1.inv (hne x)).neg
    have h3 : (((x : ℂ) + (n : ℂ) * τ) ^ 2)⁻¹ = -(-1 / ((x : ℂ) + (n : ℂ) * τ) ^ 2) := by
      rw [neg_div, neg_neg, one_div]
    rw [h3]
    exact h2
  rw [e] at hI
  unfold hkInt
  rw [e, integral_of_hasDerivAt_of_tendsto hd hI
    (Hk1.tendsto_neg_inv _ _ (tendsto_abs_atBot_atTop.comp
      (tendsto_atBot_add_const_right _ _ tendsto_id)))
    (Hk1.tendsto_neg_inv _ _ (tendsto_abs_atTop_atTop.comp
      (tendsto_atTop_add_const_right _ _ tendsto_id)))]
  simp
end Formalism.L2.Th1.F
