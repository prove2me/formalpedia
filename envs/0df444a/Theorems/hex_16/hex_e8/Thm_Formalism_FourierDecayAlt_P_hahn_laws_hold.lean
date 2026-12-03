-- Prove2me | Theorems.hex_16.hex_e8.Thm_Formalism_FourierDecayAlt_P_hahn_laws_hold
-- name    : Formalism.FourierDecayAlt.P.hahn_laws_hold
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T08:53:55.442012+00:00
-- url     : https://prove2.me/theorems/16e895b5-3a79-5948-8fb3-77a7b09f67d0
-- title:
--   P: hahn laws hold
-- statement:
--   The P construction uses the hahn laws hold property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CoordinateCommuteRaisingConstant.lean#L6114-L6123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CoordinateCommuteRaisingConstant.lean#L6114-L6123

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA MAx1

theorem Formalism.FourierDecayAlt.P.hahn_laws_hold : Formalism.FourierDecayAlt.MA.HahnLaws := by sorry
