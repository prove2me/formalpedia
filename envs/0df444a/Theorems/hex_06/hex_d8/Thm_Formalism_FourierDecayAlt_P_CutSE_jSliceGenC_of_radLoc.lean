-- Prove2me | Theorems.hex_06.hex_d8.Thm_Formalism_FourierDecayAlt_P_CutSE_jSliceGenC_of_radLoc
-- name    : Formalism.FourierDecayAlt.P.CutSE.jSliceGenC_of_radLoc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T23:25:43.056663+00:00
-- url     : https://prove2.me/theorems/06d8381e-5a57-579c-8e10-7b65dfd4afd7
-- title:
--   Cut SE: j Slice Gen C of rad Loc
-- statement:
--   The Cut SE construction uses the j Slice Gen C of rad Loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEJSliceDone.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEJSliceDone.lean#L10-L11

import Definitions.hex_66.hex_e8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEJSliceAsm
import Definitions.hex_25.hex_03.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SpectralSobolevSecondOrder
import Definitions.hex_5b.hex_92.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEJSMeas
import Definitions.hex_a2.hex_33.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEJSWordNF
import Definitions.hex_fc.hex_6a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JslHsInnerSelfNorm
import Definitions.hex_4c.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSELeibnizClsC
import Definitions.hex_9e.hex_c8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEJSliceDone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE

theorem Formalism.FourierDecayAlt.P.CutSE.jSliceGenC_of_radLoc (hR : JSRadLoc) : JSliceGenC := by sorry
