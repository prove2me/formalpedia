-- Prove2me | Theorems.hex_33.hex_06.Thm_P2M_PositivityTheory_LocInh__B_tB_dcca260501a7
-- name    : P2M_PositivityTheory_LocInh__B_tB_dcca260501a7
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:50:42.894747+00:00
-- url     : https://prove2.me/theorems/3306da17-08a7-527d-a0e6-d9cff256359c
-- title:
--   P2 M Positivity Theory Loc Inh  B t B dcca260501a7: P2 M Positivity Theory Loc Inh  B t B dcca260501a7
-- statement:
--   The P2 M Positivity Theory Loc Inh  B t B dcca260501a7 construction uses the P2 M Positivity Theory Loc Inh  B t B dcca260501a7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/FrobAinfMapFrobenius.lean#L86-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/FrobAinfMapFrobenius.lean#L86-L88

import Mathlib
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_77.hex_ce.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FrobAinfMapFrobenius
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

theorem P2M_PositivityTheory_LocInh__B_tB_dcca260501a7 : Per6.φB l (tB l) = (l : Per6.Bcris l) * tB l := by sorry

alias «PositivityTheory».«LocInh».«φB_tB» := P2M_PositivityTheory_LocInh__B_tB_dcca260501a7
