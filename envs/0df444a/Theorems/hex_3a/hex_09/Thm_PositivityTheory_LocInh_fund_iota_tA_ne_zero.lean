-- Prove2me | Theorems.hex_3a.hex_09.Thm_PositivityTheory_LocInh_fund_iota_tA_ne_zero
-- name    : PositivityTheory.LocInh.fund_iota_tA_ne_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:58:22.039947+00:00
-- url     : https://prove2.me/theorems/3a0901c2-fab1-54fb-91bb-bc317419ae32
-- title:
--   Loc Inh: fund iota t A ne zero
-- statement:
--   The Loc Inh construction uses the fund iota t A ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/FundIotaTANeZero.lean#L62-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/FundIotaTANeZero.lean#L62-L63

import Mathlib
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_77.hex_ce.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FrobAinfMapFrobenius
import Definitions.hex_49.hex_3c.Def_GroundTheory_PAdicHodge_FundamentalSeqFixed
import Definitions.hex_3f.hex_f7.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FundIotaTANeZero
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

theorem PositivityTheory.LocInh.fund_iota_tA_ne_zero : ACris.iota ℂ_[l] l (Per6.tA l) ≠ 0 := by sorry
