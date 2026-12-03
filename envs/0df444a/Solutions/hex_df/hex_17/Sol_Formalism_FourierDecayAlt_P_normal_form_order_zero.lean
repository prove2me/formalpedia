-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.normal_form_order_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T06:50:34.794508+00:00
-- url     : https://prove2.me/submissions/4aaee769-ccf4-4477-87af-47b7c7729dba

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_ea.hex_07.Thm_Formalism_FourierDecayAlt_P_multiplication_zeta_exists
import Theorems.hex_e0.hex_ad.Thm_Formalism_FourierDecayAlt_P_actual_zeta_smooth_alt
import Theorems.hex_f5.hex_93.Thm_Formalism_FourierDecayAlt_P_normal_form_order_zero_of_parts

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
theorem _root_.solution : Formalism.FourierDecayAlt.NF.NFOrder0 :=
  normal_form_order_zero_of_parts multiplication_zeta_exists actual_zeta_smooth_alt
end Formalism.FourierDecayAlt.P
