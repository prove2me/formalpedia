-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.head_jacquet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:46:34.844482+00:00
-- url     : https://prove2.me/submissions/e6092e3c-5148-4d25-8b4c-5220d8842e6c

import Definitions.hex_ed.hex_12.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SideOnePositive
import Definitions.hex_c1.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PointLevelZeroEqEmbedding
import Definitions.hex_9b.hex_25.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHBFinal
import Definitions.hex_a7.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadJacquetOfLetterAndHead
import Definitions.hex_be.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHLFinal
import Definitions.hex_c8.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadGermSmoothExtension
import Theorems.hex_11.hex_3a.Thm_Formalism_FourierDecayAlt_P_head_germ_smooth_extension
import Theorems.hex_11.hex_38.Thm_Formalism_FourierDecayAlt_P_head_jacquet_of_letter_and_head
import Theorems.hex_f7.hex_9e.Thm_Formalism_FourierDecayAlt_P_head_letter_identity


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : LevelPointCoordinates.HeadJ := head_jacquet_of_letter_and_head head_letter_identity head_germ_smooth_extension
end Formalism.FourierDecayAlt.P
