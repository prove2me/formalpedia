-- Prove2me | solution 1 for GlobalTheory.BesselGap.cut_empty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:38:43.211645+00:00
-- url     : https://prove2.me/submissions/8f54d67e-4bcc-4ed9-a098-d2f82f590e6c

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_cc.hex_90.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_BesselPeriodPositionOneEqZero
import Theorems.hex_0e.hex_bc.Thm_GlobalTheory_BesselGap_emb_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open GlobalTheory GlobalTheory.BesselGap
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.BesselGap
theorem _root_.solution (X : ThetaX D) (t j : ℕ) (hj : j < D.R.m) :
    IsEmpty ((cut X).Pos ((cut X).Xs t j) ((cut X).Ys t j) ((cut X).iXYs t j)) :=
  ⟨fun q => emb_ne X t j hj q.2⟩
end GlobalTheory.BesselGap
