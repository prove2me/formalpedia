-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.modelPlaceBuilt2_of_hat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T19:44:52.261166+00:00
-- url     : https://prove2.me/submissions/6166ac5f-687d-44c7-936b-f71cf186e30f

import Definitions.hex_c2.hex_ff.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutTop
import Definitions.hex_98.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDQQAsm
import Definitions.hex_e7.hex_76.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JAdjTrQQOfThree
import Definitions.hex_ba.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAStarOp
import Definitions.hex_ec.hex_98.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelPlaceBuilt2OfHat
import Theorems.hex_42.hex_db.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_jAdjTrQQ_of_three
import Theorems.hex_72.hex_1f.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_star_operator_transfer_holds
import Theorems.hex_6b.hex_37.Thm_Formalism_FourierDecayAlt_P_CutMP_jDecayTrQQ_of_open
import Theorems.hex_71.hex_21.Thm_Formalism_FourierDecayAlt_P_CutMP_modelPlaceBuilt2_of_genTransfer


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
namespace Formalism.FourierDecayAlt.P.CutMP
theorem _root_.solution (hJ : JfSmoothDS) (hG : Gauge.GC.GenTransfer)
    (hHat : JDHatOpQQ) (hBdd : JA.JABddOpQQ) : Formalism.FourierDecayAlt.JCT.ModelPlaceBuilt2 :=
  modelPlaceBuilt2_of_genTransfer hJ hG (jDecayTrQQ_of_open hHat) (JA.jAdjTrQQ_of_three hHat hBdd JA.star_operator_transfer_holds)
end Formalism.FourierDecayAlt.P.CutMP
