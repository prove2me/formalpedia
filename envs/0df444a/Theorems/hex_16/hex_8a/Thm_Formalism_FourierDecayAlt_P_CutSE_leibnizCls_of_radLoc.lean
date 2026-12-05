-- Prove2me | Theorems.hex_16.hex_8a.Thm_Formalism_FourierDecayAlt_P_CutSE_leibnizCls_of_radLoc
-- name    : Formalism.FourierDecayAlt.P.CutSE.leibnizCls_of_radLoc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T23:25:39.325873+00:00
-- url     : https://prove2.me/theorems/168ac2d2-6a78-5004-a8a4-e24f5d7ea241
-- title:
--   Cut SE: leibniz Cls of rad Loc
-- statement:
--   The Cut SE construction uses the leibniz Cls of rad Loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEJSliceDone.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEJSliceDone.lean#L13-L14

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

theorem Formalism.FourierDecayAlt.P.CutSE.leibnizCls_of_radLoc (hR : JSRadLoc) : LeibnizCls := by sorry
