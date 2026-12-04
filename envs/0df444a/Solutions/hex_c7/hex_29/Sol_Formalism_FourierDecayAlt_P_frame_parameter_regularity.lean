-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.frame_parameter_regularity
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:10:45.493674+00:00
-- url     : https://prove2.me/submissions/9fda82b6-4e58-49ec-8062-8ab07adf48f2

import Definitions.hex_23.hex_ef.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutFP
import Definitions.hex_4f.hex_cc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GoodAlt
import Definitions.hex_29.hex_52.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameParameterRegularity
import Theorems.hex_9b.hex_a8.Thm_Formalism_FourierDecayAlt_P_CutFP_frameParam_of
import Theorems.hex_27.hex_84.Thm_Formalism_FourierDecayAlt_P_good_function_leaf
import Theorems.hex_6e.hex_b1.Thm_Formalism_FourierDecayAlt_P_good_transfer_leaf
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
theorem solution : PBI.FrameParam := by
  exact CutFP.frameParam_of good_function_leaf good_transfer_leaf
