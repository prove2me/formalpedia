-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.CutMP.JA.smooth_forms_stability_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T04:33:23.279497+00:00
-- url     : https://prove2.me/submissions/16f7d762-dbfa-4ab5-8540-5dfc73adc6b7

import Definitions.hex_e6.hex_79.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStableOfAdj
import Definitions.hex_60.hex_19.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStableAdjComm
import Definitions.hex_b7.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStable
import Theorems.hex_76.hex_55.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_FFS_adjoint_commutation_holds
import Theorems.hex_88.hex_a2.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_FFS_jAFFStable_of_adjComm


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
theorem _root_.solution : JAFFStable := FFS.jAFFStable_of_adjComm FFS.adjoint_commutation_holds
end Formalism.FourierDecayAlt.P.CutMP.JA
