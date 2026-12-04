-- Prove2me | Theorems.hex_42.hex_db.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_jAdjTrQQ_of_three
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.jAdjTrQQ_of_three
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:55:06.365249+00:00
-- url     : https://prove2.me/theorems/42db6554-06f2-56c9-8127-047e5f8a7a76
-- title:
--   JA: j Adj Tr QQ of three
-- statement:
--   The JA construction uses the j Adj Tr QQ of three property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/JAdjTrQQOfThree.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/JAdjTrQQOfThree.lean#L6-L7

import Definitions.hex_7d.hex_86.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAQQOpen
import Definitions.hex_e6.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAAdjDone
import Definitions.hex_e7.hex_76.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JAdjTrQQOfThree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA

theorem Formalism.FourierDecayAlt.P.CutMP.JA.jAdjTrQQ_of_three (h1 : JDHatOpQQ) (h7 : JABddOpQQ) (h11 : JAStarOp) : JAdjTrQQ := by sorry
