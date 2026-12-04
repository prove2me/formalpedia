-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.ER.beta_form_congr_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T18:31:18.750497+00:00
-- url     : https://prove2.me/submissions/a3aca7fd-e88e-4071-be68-d8ace02a7283

import Definitions.hex_cb.hex_f4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutER
import Definitions.hex_7e.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutERCap
import Theorems.hex_9c.hex_0f.Thm_Formalism_FourierDecayAlt_P_JFxG_betaBig_congr
import Theorems.hex_05.hex_31.Thm_Formalism_FourierDecayAlt_P_Qx8_JF_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.ER
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
open scoped ComplexConjugate
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.CutMP.ER
theorem _root_.solution : BetaCongr := by
  intro k r Wp Wq _ _ _ _ _ _ D F F₁ F' F₁' hF hF'
  unfold B.beta
  refine Formalism.FourierDecayAlt.P.JFxG.betaBig_congr D (fun g hg => ?_) (fun g hg => ?_)
  · have h := Formalism.FourierDecayAlt.P.Qx8.JF_congr D (F := F) (F' := F₁) (a := 1) (fun g hg => by rw [one_smul, hF g hg]) hg.1
    rw [h, one_smul]
  · have h := Formalism.FourierDecayAlt.P.Qx8.JF_congr D (F := F') (F' := F₁') (a := 1) (fun g hg => by rw [one_smul, hF' g hg]) hg.1
    rw [h, one_smul]
end Formalism.FourierDecayAlt.P.CutMP.ER
