-- Prove2me | Theorems.hex_41.hex_b6.Thm_Formalism_FourierDecayAlt_P_analytic_units_hold
-- name    : Formalism.FourierDecayAlt.P.analytic_units_hold
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T08:14:09.071169+00:00
-- url     : https://prove2.me/theorems/41b67164-545c-54b4-a296-6d961fdb9857
-- title:
--   P: analytic units hold
-- statement:
--   The P construction uses the analytic units hold property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CoordinateCommuteRaisingConstant.lean#L6064-L6066
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CoordinateCommuteRaisingConstant.lean#L6064-L6066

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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt MAx1.An
open scoped ComplexConjugate

theorem Formalism.FourierDecayAlt.P.analytic_units_hold : Formalism.FourierDecayAlt.MA.AnUnits := by sorry
