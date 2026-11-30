-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.vanishing_at_relevant_points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:05:14.267+00:00
-- url     : https://prove2.me/submissions/140985e8-4fe2-4063-b2e8-b31a31db7ca3

import Definitions.hex_29.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellVanishingDifferential
import Definitions.hex_5f.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BudgetClassEstimate
import Definitions.hex_1e.hex_4c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VanishingAtRelevantPoints
import Theorems.hex_f1.hex_92.Thm_Formalism_FourierDecayAlt_P_budget_class_estimate
import Theorems.hex_56.hex_02.Thm_Formalism_FourierDecayAlt_P_vanishing_of_budget_and_density


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution (hJ : C6.JCommuteBig) (hD : C6.LemmaDens) : C6.Vanishing :=
  vanishing_of_budget_and_density hJ budget_class_estimate hD
end Formalism.FourierDecayAlt.P
