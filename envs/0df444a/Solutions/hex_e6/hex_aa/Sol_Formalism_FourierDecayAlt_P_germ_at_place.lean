-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.germ_at_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:09:21.705331+00:00
-- url     : https://prove2.me/submissions/0e74e41b-1a9b-457b-b16c-70e3f13243b9

import Definitions.hex_ec.hex_fb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceAtApply
import Definitions.hex_e6.hex_c3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbGermRateLowBOfParts
import Definitions.hex_f6.hex_82.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermConstant
import Definitions.hex_a2.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaCongrRight
import Definitions.hex_a9.hex_c7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceIntegralCutoff
import Definitions.hex_10.hex_3f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceGermPoints
import Definitions.hex_7a.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceOrbitalBlock
import Definitions.hex_c3.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermRateLowerBound
import Theorems.hex_7c.hex_69.Thm_Formalism_FourierDecayAlt_P_FormNormSumIdentities_germPlace_of
import Theorems.hex_47.hex_e6.Thm_Formalism_FourierDecayAlt_P_form_model
import Theorems.hex_da.hex_b1.Thm_Formalism_FourierDecayAlt_P_slice_germ_points
import Theorems.hex_01.hex_28.Thm_Formalism_FourierDecayAlt_P_slice_integral_cutoff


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
theorem _root_.solution : FormNormSumIdentities.GermPlace :=
  FormNormSumIdentities.germPlace_of slice_integral_cutoff slice_germ_points form_model
end Formalism.FourierDecayAlt.P
