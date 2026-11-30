-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Model_SpreadBundle_proof_97b6d71d1207
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:12:11.417481+00:00
-- url     : https://prove2.me/submissions/c74e3266-6e3b-4f4e-b8ba-37f8ca5b019b

import Mathlib
import Definitions.hex_91.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_Statements
import Definitions.hex_75.hex_43.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsSpreadNbhd
import Definitions.hex_90.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsInvOpenInside
import Definitions.hex_80.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PSpreadBundle
import Theorems.hex_2c.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Model_IsVectorBundle_pullback_of_isOpenImmersion_44cff00e867b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Model
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
noncomputable section
universe u
namespace GroundTheory.Heights₂.Heights.Model
namespace SpreadBundle
theorem _root_.solution (h₁ : SpreadBundleNbhd.Statement) (h₂ : InvOpenInside.Statement) :
    SpreadBundle.Statement := by
  intro X f _ _ p E hE
  obtain ⟨W, hW, E', hE', ⟨e⟩⟩ := h₁ X f p E hE
  obtain ⟨m, hm0, hmp, hmW⟩ := h₂ X f p W hW
  refine ⟨m, hm0, hmp, fun n hmn hn => ?_⟩
  have hle : invOpen f n ≤ W := by
    obtain ⟨k, rfl⟩ := hmn
    refine le_trans ?_ hmW
    rw [Nat.cast_mul]
    exact invOpen_mul_le_left f m k
  have comp : toInvOpen f (ZLoc p) n (isUnit_intCast_zLoc p n hn) ≫ X.homOfLE hle =
      toOpen f (ZLoc p) W hW := by
    rw [← cancel_mono W.ι]
    simp [Scheme.homOfLE_ι, toOpen, IsOpenImmersion.lift_fac]
  exact ⟨(Scheme.Modules.pullback (X.homOfLE hle)).obj E',
    hE'.pullback_of_isOpenImmersion _,
    ⟨(Scheme.Modules.pullbackComp _ (X.homOfLE hle)).app E' ≪≫
      (Scheme.Modules.pullbackCongr comp).app E' ≪≫ e⟩⟩
end SpreadBundle
end GroundTheory.Heights₂.Heights.Model
