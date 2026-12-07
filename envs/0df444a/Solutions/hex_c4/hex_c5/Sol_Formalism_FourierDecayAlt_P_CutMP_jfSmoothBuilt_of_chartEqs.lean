-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.jfSmoothBuilt_of_chartEqs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:28:44.350888+00:00
-- url     : https://prove2.me/submissions/23b031b9-f143-4791-85c7-41319f00233a

import Definitions.hex_d6.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelPlaceBuilt2OfPublished
import Definitions.hex_b2.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEllRegW
import Definitions.hex_a1.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelPlaceBuilt2OfChartEqs
import Theorems.hex_ac.hex_5b.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_elliptic_regularity_weighted
import Theorems.hex_50.hex_43.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_jfSmoothBuilt_of_chart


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
theorem _root_.solution (hE : SmoothTransferRegularity.ChartEqs) : JfSmoothBuilt :=
  SmoothTransferRegularity.jfSmoothBuilt_of_chart hE SmoothTransferRegularity.elliptic_regularity_weighted
end Formalism.FourierDecayAlt.P.CutMP
