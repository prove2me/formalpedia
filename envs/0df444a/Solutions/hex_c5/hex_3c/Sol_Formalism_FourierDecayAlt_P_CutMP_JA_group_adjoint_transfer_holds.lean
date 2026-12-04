-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.group_adjoint_transfer_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T07:03:51.019945+00:00
-- url     : https://prove2.me/submissions/86d105ba-7460-4e00-9a44-f3e0b58b094e

import Definitions.hex_60.hex_19.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStableAdjComm
import Definitions.hex_fb.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJALocOpAdjProof
import Definitions.hex_c7.hex_d6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJALocDone
import Definitions.hex_76.hex_e3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGroupAdjJComm
import Definitions.hex_8d.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGroupAdj
import Definitions.hex_b7.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStable
import Definitions.hex_e6.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAAdjDone
import Theorems.hex_56.hex_f3.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_group_action_commutation_holds
import Theorems.hex_b7.hex_c3.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_jAGroupAdj_of_jComm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
namespace Formalism.FourierDecayAlt.P.CutMP.JA
theorem _root_.solution : JAGroupAdj := jAGroupAdj_of_jComm group_action_commutation_holds
end Formalism.FourierDecayAlt.P.CutMP.JA
