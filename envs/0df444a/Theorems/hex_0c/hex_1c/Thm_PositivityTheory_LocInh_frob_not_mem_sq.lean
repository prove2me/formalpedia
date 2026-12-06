-- Prove2me | Theorems.hex_0c.hex_1c.Thm_PositivityTheory_LocInh_frob_not_mem_sq
-- name    : PositivityTheory.LocInh.frob_not_mem_sq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:50:43.644059+00:00
-- url     : https://prove2.me/theorems/0c1ce5fb-ae10-592c-a83d-d96f0292670b
-- title:
--   Loc Inh: frob not mem sq
-- statement:
--   The Loc Inh construction uses the frob not mem sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/FrobAinfMapFrobenius.lean#L50-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/FrobAinfMapFrobenius.lean#L50-L55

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

theorem PositivityTheory.LocInh.frob_not_mem_sq {R : Type} [CommRing R] [IsDomain R] {t : R} (ht : Irreducible t) :
    t ∉ Ideal.span {t} ^ 2 := by sorry
