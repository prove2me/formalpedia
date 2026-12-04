-- Prove2me | solution 1 for P2M_Formalism_FourierDecayAlt_P_CutMP_modelPlaceBuilt2_of_3__6ba08e73cebe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T11:59:29.831867+00:00
-- url     : https://prove2.me/submissions/0c7b1798-f0a6-47fe-bf18-bddbf5e037cd

import Definitions.hex_b7.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutRegFF
import Definitions.hex_32.hex_42.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutRegFFName
import Theorems.hex_ad.hex_c2.Thm_Formalism_FourierDecayAlt_P_CutMP_modelPlaceBuilt2_of_3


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
theorem _root_.solution (hJ : JfSmoothBuilt) (h3 : ModelPlaceBuilt3) : Formalism.FourierDecayAlt.JCT.ModelPlaceBuilt2 :=
  modelPlaceBuilt2_of_3 hJ h3
end Formalism.FourierDecayAlt.P.CutMP
