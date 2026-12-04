-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBG.presGV_tL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T15:54:09.512974+00:00
-- url     : https://prove2.me/submissions/6aca64c6-e55a-4dc1-a51f-76b736bd1c9a

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_6a.hex_ff.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CvRhoOfParts
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_bd.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGCongr
import Theorems.hex_91.hex_27.Thm_Formalism_FourierDecayAlt_P_PBG_presGV_qminorOp
import Theorems.hex_35.hex_4a.Thm_Formalism_FourierDecayAlt_P_PBG_presGV_chatL
import Theorems.hex_ab.hex_b5.Thm_Formalism_FourierDecayAlt_P_PBG_presGV_chat2L

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBG
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k ρ : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
namespace Formalism.FourierDecayAlt.P.PBG
theorem _root_.solution (z z' : Fin (2 * ρ + k + 1) → ℂ) (i : Fin (ρ + 1)) (Y : ℂ) (p q : Fin 2) :
    PresGV (Q.tL k ρ z z' i Y p q : (B.Mat k ρ → V) → (B.Mat k ρ → V)) := by
  intro f f₂ h g hg
  fin_cases p <;> fin_cases q
  · exact presGV_qminorOp _ _ _ f f₂ h g hg
  · show -(Q.chatL _ _ _ _ _ f) g = -(Q.chatL _ _ _ _ _ f₂) g
    rw [presGV_chatL _ _ _ _ f f₂ h g hg]
  · show -(Q.chatL _ _ _ _ _ f) g = -(Q.chatL _ _ _ _ _ f₂) g
    rw [presGV_chatL _ _ _ _ f f₂ h g hg]
  · show -(Q.chat2L _ _ _ _ _ _ _ f) g = -(Q.chat2L _ _ _ _ _ _ _ f₂) g
    rw [presGV_chat2L _ _ _ _ _ _ f f₂ h g hg]
end Formalism.FourierDecayAlt.P.PBG
