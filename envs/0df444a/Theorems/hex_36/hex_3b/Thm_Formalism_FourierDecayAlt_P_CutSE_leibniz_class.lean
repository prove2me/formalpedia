-- Prove2me | Theorems.hex_36.hex_3b.Thm_Formalism_FourierDecayAlt_P_CutSE_leibniz_class
-- name    : Formalism.FourierDecayAlt.P.CutSE.leibniz_class
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T20:13:04.335648+00:00
-- url     : https://prove2.me/theorems/363b68bd-d53d-580f-b240-b24d5783cb09
-- title:
--   Cut SE: leibniz class
-- statement:
--   The Cut SE construction uses the leibniz class property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSE_TopSpec.lean#L9-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSE_TopSpec.lean#L9-L9

import Definitions.hex_43.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSETopHer
import Definitions.hex_23.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEOneLetterDens
import Definitions.hex_9e.hex_c8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEJSliceDone
import Definitions.hex_c2.hex_03.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEJSRadLoc
import Definitions.hex_5c.hex_a3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialIdentityOfSpectralData
import Definitions.hex_b3.hex_c3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSE_TopSpec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE

theorem Formalism.FourierDecayAlt.P.CutSE.leibniz_class : LeibnizCls := by sorry
