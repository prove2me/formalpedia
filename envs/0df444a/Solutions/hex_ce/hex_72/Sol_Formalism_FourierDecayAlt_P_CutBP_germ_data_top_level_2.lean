-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.CutBP.germ_data_top_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:48:51.675358+00:00
-- url     : https://prove2.me/submissions/d0562a8c-8696-4524-8b84-e46d1077c822

import Definitions.hex_fe.hex_cb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermTopA
import Definitions.hex_0c.hex_f6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermTopB
import Definitions.hex_d6.hex_e8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermTopC
import Definitions.hex_61.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermTopD
import Definitions.hex_6e.hex_80.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermTopFields
import Definitions.hex_1f.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermTopAll
import Theorems.hex_52.hex_d1.Thm_Formalism_FourierDecayAlt_P_CutBP_GT_field_locality
import Theorems.hex_5c.hex_ed.Thm_Formalism_FourierDecayAlt_P_CutBP_GT_field_measurability
import Theorems.hex_79.hex_e4.Thm_Formalism_FourierDecayAlt_P_CutBP_GT_field_mem_unitary
import Theorems.hex_ff.hex_5f.Thm_Formalism_FourierDecayAlt_P_CutBP_GT_field_supremum
import Theorems.hex_08.hex_61.Thm_Formalism_FourierDecayAlt_P_CutBP_GT_germDataTopAll_of_parts
import Theorems.hex_d4.hex_ef.Thm_Formalism_FourierDecayAlt_P_CutBP_GT_top_level_Y_continuity
import Theorems.hex_4a.hex_75.Thm_Formalism_FourierDecayAlt_P_CutBP_GT_top_level_fibre
import Theorems.hex_68.hex_e6.Thm_Formalism_FourierDecayAlt_P_CutBP_GT_top_level_germ_leading
import Theorems.hex_ad.hex_9a.Thm_Formalism_FourierDecayAlt_P_CutBP_GT_top_level_gram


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
theorem _root_.solution : GermDataTopAll :=
  GT.germDataTopAll_of_parts GT.top_level_gram GT.top_level_germ_leading GT.top_level_fibre GT.top_level_Y_continuity
    GT.field_mem_unitary GT.field_supremum GT.field_measurability GT.field_locality
end Formalism.FourierDecayAlt.P.CutBP
