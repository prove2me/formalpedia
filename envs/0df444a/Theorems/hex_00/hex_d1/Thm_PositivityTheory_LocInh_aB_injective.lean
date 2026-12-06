-- Prove2me | Theorems.hex_00.hex_d1.Thm_PositivityTheory_LocInh_aB_injective
-- name    : PositivityTheory.LocInh.aB_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:57:59.356303+00:00
-- url     : https://prove2.me/theorems/00d1bf8d-0cf6-5f29-81cb-68d56a185498
-- title:
--   Loc Inh: a B injective
-- statement:
--   The Loc Inh construction uses the a B injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/AinfMapSurjective.lean#L90-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/AinfMapSurjective.lean#L90-L95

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

theorem PositivityTheory.LocInh.aB_injective : Function.Injective (Per6.aB l) := by sorry
