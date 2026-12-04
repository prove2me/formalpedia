-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.level_transport_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T13:42:08.9972+00:00
-- url     : https://prove2.me/submissions/28da1cb1-7641-4862-a0bc-7eda79a51ec8

import Definitions.hex_7a.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevTransportU
import Definitions.hex_66.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelTransport
import Definitions.hex_9c.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PTieUL
import Theorems.hex_f1.hex_e2.Thm_Formalism_FourierDecayAlt_P_PTieUL_levTransportU

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ENNReal NNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.P.PTie.LevTransportU := PTieUL.levTransportU
end Formalism.FourierDecayAlt.P
