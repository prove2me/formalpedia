-- Prove2me | Theorems.hex_33.hex_0a.Thm_GlobalTheory_Survey_PiTwistNegation_halfEX_iff_le
-- name    : GlobalTheory.Survey.PiTwistNegation.halfEX_iff_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:49:47.748259+00:00
-- url     : https://prove2.me/theorems/330a8873-da64-46cb-a760-697286f94262
-- title:
--   Pi Twist Negation: half EX iff le
-- statement:
--   The Pi Twist Negation construction uses the half EX iff le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/LevelGroupExamples/PiTwistNegation.lean#L52-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/LevelGroupExamples/PiTwistNegation.lean#L52-L75

import Mathlib
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_e8.hex_77.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_PiTwistNegation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Survey GlobalTheory.Survey.PiTwistNegation
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {D : D7}

theorem GlobalTheory.Survey.PiTwistNegation.halfEX_iff_le (T : Core D) (h : LawsM T) (X : ErrX D) :
    HalfEX T X ↔ ∀ i, T.Q.l.Mb ≤ Ideal.span {barE D (X.piG i)} := by sorry
