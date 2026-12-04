-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.word_smooth_partial_bessel
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:10:45.489082+00:00
-- url     : https://prove2.me/submissions/1753eca1-212c-4b2a-a7b1-2b05d717a429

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
theorem solution : CutHB.WordSmooth := by
  exact PartialBesselWordSmoothness.wordSmooth_of proper_left_variables_domain
