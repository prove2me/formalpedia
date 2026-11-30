-- Prove2me | Theorems.hex_17.hex_9f.Thm_GlobalTheory_TrivialValuationTest_ordQ_smul
-- name    : GlobalTheory.TrivialValuationTest.ordQ_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:48:42.843942+00:00
-- url     : https://prove2.me/theorems/179fe582-83bd-4489-9bc7-5005a79e94e0
-- title:
--   Trivial Valuation Test: ord Q smul
-- statement:
--   The Trivial Valuation Test construction uses the ord Q smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/RegularityFirstClauseBot.lean#L43-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/RegularityFirstClauseBot.lean#L43-L47

import Mathlib
import Definitions.hex_bf.hex_79.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegQFree
import Definitions.hex_b3.hex_86.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_RegularityFirstClauseBot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TrivialValuationTest
open Formalism.L2.Pj Formalism.L2.PjFree NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}

theorem GlobalTheory.TrivialValuationTest.ordQ_smul (q : QPt Xo c) {a : c.F} (ha : a ≠ 0) (f : Rul Xo c) :
    ordQ Xo c q (a • f) = ordQ Xo c q f := by sorry
