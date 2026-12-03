-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.representation_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T08:56:58.102706+00:00
-- url     : https://prove2.me/submissions/9d59548a-4eb7-4b85-8419-60925d99962d

import Definitions.hex_28.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedLocSec
import Definitions.hex_99.hex_a1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadicalReductionOperator
import Definitions.hex_d8.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedF
import Theorems.hex_59.hex_7b.Thm_Formalism_FourierDecayAlt_P_local_logarithm_unitary
import Theorems.hex_c5.hex_df.Thm_Formalism_FourierDecayAlt_P_representation_smooth_of_log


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
theorem _root_.solution : NFRadRedS.RepSmooth := representation_smooth_of_log local_logarithm_unitary
end Formalism.FourierDecayAlt.P
