-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.word_smooth_partial_bessel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:51:56.301483+00:00
-- url     : https://prove2.me/submissions/d63ce058-d470-4ffc-9468-6b6b48246051

import Definitions.hex_79.hex_1f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordSmoothPartialBesselInduction
import Definitions.hex_7e.hex_90.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ProperDomP
import Definitions.hex_26.hex_3d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordSmoothPartialBessel
import Theorems.hex_06.hex_a0.Thm_Formalism_FourierDecayAlt_P_PartialBesselWordSmoothness_wordSmooth_of
import Theorems.hex_e7.hex_40.Thm_Formalism_FourierDecayAlt_P_proper_left_variables_domain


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
theorem _root_.solution : CutHB.WordSmooth := PartialBesselWordSmoothness.wordSmooth_of proper_left_variables_domain
end Formalism.FourierDecayAlt.P
