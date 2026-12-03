-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBG.presGV_foldr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T06:51:24.664623+00:00
-- url     : https://prove2.me/submissions/6dfe96f2-6166-4c97-8b52-f34bbfd2d865

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_6a.hex_ff.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CvRhoOfParts
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_bd.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGCongr
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Matrix Finset
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBG
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k ρ : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
namespace Formalism.FourierDecayAlt.P.PBG
theorem _root_.solution : ∀ (L : List ((B.Mat k ρ → V) → (B.Mat k ρ → V))), (∀ T ∈ L, PresGV T) →
    PresGV (fun f => L.foldr (fun T h => T h) f)
  | [], _ => fun _ _ h g hg => h g hg
  | T :: L, hL => fun f f₂ h g hg => by
      simp only [List.foldr_cons]
      exact hL T (by simp) _ _ (solution L (fun T' hT' => hL T' (by simp [hT'])) f f₂ h) g hg
end Formalism.FourierDecayAlt.P.PBG
