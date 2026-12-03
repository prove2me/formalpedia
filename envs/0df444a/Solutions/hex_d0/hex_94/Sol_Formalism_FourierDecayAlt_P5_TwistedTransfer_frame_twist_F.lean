-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.TwistedTransfer.frame_twist_F
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:35:46.549157+00:00
-- url     : https://prove2.me/submissions/e72837cd-bdf9-43c3-8a55-b60e789f93ac

import Definitions.hex_af.hex_26.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockTwist
import Definitions.hex_63.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InsCombineMk
import Theorems.hex_d5.hex_d1.Thm_Formalism_FourierDecayAlt_P5_TwistedTransfer_frame_twist
import Theorems.hex_55.hex_1d.Thm_Formalism_FourierDecayAlt_P5_TwistedTransfer_WaveHyp_wt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5
open Formalism.FourierDecayAlt.Wd Formalism.YangianSpanCharacter.T
open Formalism.FourierDecayAlt.P5.TwistedTransfer
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype S] [DecidableEq S] {r : ℕ}
variable {L : R.LevelData A r} {st : Fr.Start A} {f fi : A} {s : ℂ}
namespace Formalism.FourierDecayAlt.P5.TwistedTransfer
theorem _root_.solution (hL : Fr.IsStarLevel L) (hst : Fr.IsLevelStart L st) (hW : WaveHyp L st f fi s)
    (w : List (Letter ℂ S)) (hw : Fr.admitted st w) :
    (Fr.ofWord L st w).F * Vw f s w = io f * (Fr.ofWord L st w).F ∧
      Commute (io f : SlopeTestRemainingChoices S A) ((Fr.ofWord L st w).d L) := by
  obtain ⟨-, hc, -, hF⟩ := frame_twist hL hst hW w hw
  refine ⟨hF, ?_⟩
  unfold Formalism.FourierDecayAlt.Fr.FrameData.d
  exact ((WaveHyp.wt (S := S) hW).pow_right _).mul_right hc
end Formalism.FourierDecayAlt.P5.TwistedTransfer
