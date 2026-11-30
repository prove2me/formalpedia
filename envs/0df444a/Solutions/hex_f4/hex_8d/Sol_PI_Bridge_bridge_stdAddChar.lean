-- Prove2me | solution 1 for PI.Bridge.bridge_stdAddChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:36:28.410619+00:00
-- url     : https://prove2.me/submissions/403da835-5992-4fbe-a357-835113dcf18a

import Definitions.hex_04.hex_78.Def_Formalism_UnipotentAdelicQuotients_StdAdditiveCharExists
import Definitions.hex_94.hex_17.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_StdCharTR
import Definitions.hex_90.hex_ef.Def_Formalism_PeriodIntegrals_ExplicitFormulaCounts_BridgeStdAddChar
import Theorems.hex_82.hex_b7.Thm_stdCharTR


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open PI PI.Bridge
namespace PI.Bridge
theorem _root_.solution : HeckeCharacterZeroLocus.StdAdditiveCharExists := by
  have h := stdCharTR
  unfold PI.StdCharTR.Target at h
  unfold HeckeCharacterZeroLocus.StdAdditiveCharExists
  intro F _ _ hF
  obtain ⟨ψ, hψ, hinf⟩ := h F hF
  unfold Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.IsCharAF at hψ
  obtain ⟨hc, hn, hk, x₀, hx₀⟩ := hψ

  refine ⟨ψ.compAddMonoidHom (-(AddMonoidHom.id _)), ?_, ?_, ?_, ?_, ?_⟩
  · change Continuous (fun x => ψ (-x))
    exact hc.comp continuous_neg
  · intro x
    change ‖ψ (-x)‖ = 1
    exact hn _
  · intro a
    change ψ (-(algebraMap F _ a)) = 1
    rw [← map_neg]
    exact hk (-a)
  · refine ⟨-x₀, ?_⟩
    change ψ (- -x₀) ≠ 1
    rw [neg_neg]
    exact hx₀
  · intro x
    change ψ (-_) = _
    rw [AddChar.map_neg_eq_inv, Complex.exp_neg, ← hinf x]
    rfl
end PI.Bridge
