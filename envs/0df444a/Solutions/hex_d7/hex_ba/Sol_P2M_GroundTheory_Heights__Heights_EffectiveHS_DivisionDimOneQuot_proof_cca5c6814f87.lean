-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_proof_cca5c6814f87
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:40:26.228161+00:00
-- url     : https://prove2.me/submissions/53b61e05-7522-4b9f-9ec6-8a4482c5fa6a

import Mathlib
import Definitions.hex_eb.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_DivisionDimOneQuot
import Definitions.hex_54.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionDimOneQuot
import Theorems.hex_2f.hex_67.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_quot_holoOn_5d7dc5cc3a79
import Theorems.hex_bd.hex_5d.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_quot_compat_05d0af1543d7
import Theorems.hex_ab.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_quot_mul_314c559e4f17

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open DivisionDimOneQuot
namespace GroundTheory.Heights₂.Heights.EffectiveHS
namespace DivisionDimOneQuot
theorem _root_.solution : DivisionDimOneQuot.Statement := by
  intro T X Z hT F hF hfil
  obtain ⟨m, rfl⟩ : ∃ m, T = m + 1 := ⟨T - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hfil ⊢
  refine ⟨quot X (Z.s 0) F m, ⟨fun j => quot_holoOn Z hF hfil j,
    fun j k x hx => quot_compat Z hF hfil j k x hx, fun j x hx => ?_⟩, ?_⟩
  · simp [quot, hx, hF.2.2 j x hx]
  · funext j x
    simp only [Pi.mul_apply, Pi.pow_apply]
    exact quot_mul Z hF hfil j x
end DivisionDimOneQuot
end GroundTheory.Heights₂.Heights.EffectiveHS
