-- Prove2me | Theorems.hex_31.hex_7d.Thm_P2M_PositivityTheory_LocInh__O_one_2e6baeb5f902
-- name    : P2M_PositivityTheory_LocInh__O_one_2e6baeb5f902
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:58:49.352481+00:00
-- url     : https://prove2.me/theorems/317ddf8b-aefb-5df5-a703-50a5284a4f03
-- title:
--   P2 M Positivity Theory Loc Inh  O one 2e6baeb5f902: P2 M Positivity Theory Loc Inh  O one 2e6baeb5f902
-- statement:
--   The P2 M Positivity Theory Loc Inh  O one 2e6baeb5f902 construction uses the P2 M Positivity Theory Loc Inh  O one 2e6baeb5f902 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/AinfMapSurjective.lean#L59-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/AinfMapSurjective.lean#L59-L60

import Mathlib
import Definitions.hex_77.hex_ce.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FrobAinfMapFrobenius
import Definitions.hex_ad.hex_fe.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AinfMapSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open GroundTheory.PAdicHodge Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {l : ℕ} [Fact l.Prime]

theorem P2M_PositivityTheory_LocInh__O_one_2e6baeb5f902 : ζO l 1 ≠ 1 := by sorry

alias «PositivityTheory».«LocInh».«ζO_one» := P2M_PositivityTheory_LocInh__O_one_2e6baeb5f902
