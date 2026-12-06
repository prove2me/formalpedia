-- Prove2me | Theorems.hex_20.hex_5b.Thm_Formalism_FourierDecayAlt_P_star_rule_x0
-- name    : Formalism.FourierDecayAlt.P.star_rule_x0
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:17:11.356175+00:00
-- url     : https://prove2.me/theorems/205b17ae-ae1a-54cd-9617-66c633b5b964
-- title:
--   P: star rule x0
-- statement:
--   The P construction uses the star rule x0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/Hpart1SingleEs.lean#L53-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/Hpart1SingleEs.lean#L53-L68

import Definitions.hex_6c.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftRuleLevelPoint
import Definitions.hex_14.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHL2
import Definitions.hex_24.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Hpart1SingleEs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.LevelPointCoordinates

theorem Formalism.FourierDecayAlt.P.star_rule_x0 : CutHL.ConjugateActionRuleAtBasePoint := by sorry
