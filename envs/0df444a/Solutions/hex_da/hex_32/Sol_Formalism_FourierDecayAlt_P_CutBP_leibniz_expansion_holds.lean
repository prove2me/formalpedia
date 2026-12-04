-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.leibniz_expansion_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T17:30:00.652562+00:00
-- url     : https://prove2.me/submissions/591e945a-a761-4a6f-981a-57dc226c484b

import Definitions.hex_d1.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFLeib
import Definitions.hex_04.hex_51.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointLeibnizExpansion
import Definitions.hex_f0.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HomogeneityNaturalDegree
import Definitions.hex_fc.hex_36.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFLeibExp
import Theorems.hex_0f.hex_14.Thm_Formalism_FourierDecayAlt_P_CutBP_LeibExp_exp_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
namespace Formalism.FourierDecayAlt.P.CutBP
theorem _root_.solution : NFLeibExp := by
  unfold NFLeibExp
  intro k r Wp Wq _ _ _ _ Bs w hw
  exact LeibExp.exp_main Bs w hw
end Formalism.FourierDecayAlt.P.CutBP
