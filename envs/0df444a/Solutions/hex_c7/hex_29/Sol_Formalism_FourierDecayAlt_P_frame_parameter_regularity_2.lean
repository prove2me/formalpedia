-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.frame_parameter_regularity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:15:15.473727+00:00
-- url     : https://prove2.me/submissions/ad8ae38d-23a7-40b4-80e0-a6ddfddf7c1e

import Definitions.hex_23.hex_ef.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutFP
import Definitions.hex_4f.hex_cc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GoodAlt
import Definitions.hex_29.hex_52.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameParameterRegularity
import Theorems.hex_27.hex_84.Thm_Formalism_FourierDecayAlt_P_good_function_leaf
import Theorems.hex_6e.hex_b1.Thm_Formalism_FourierDecayAlt_P_good_transfer_leaf
import Theorems.hex_9b.hex_a8.Thm_Formalism_FourierDecayAlt_P_CutFP_frameParam_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : PBI.FrameParam :=
  CutFP.frameParam_of good_function_leaf good_transfer_leaf
end Formalism.FourierDecayAlt.P
