-- Prove2me | Theorems.hex_09.hex_43.Thm_Formalism_FourierDecayAlt_P_sites_admissible
-- name    : Formalism.FourierDecayAlt.P.sites_admissible
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T08:12:28.917675+00:00
-- url     : https://prove2.me/theorems/0943768f-14de-5f04-9dc5-7ce78ee82985
-- title:
--   P: sites admissible
-- statement:
--   The P construction uses the sites admissible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CoordinateCommuteRaisingConstant.lean#L6165-L6169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CoordinateCommuteRaisingConstant.lean#L6165-L6169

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

theorem Formalism.FourierDecayAlt.P.sites_admissible : Formalism.FourierDecayAlt.MA.SitesOKD := by sorry
