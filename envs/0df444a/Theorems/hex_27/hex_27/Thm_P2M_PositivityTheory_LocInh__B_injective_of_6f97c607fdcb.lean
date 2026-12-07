-- Prove2me | Theorems.hex_27.hex_27.Thm_P2M_PositivityTheory_LocInh__B_injective_of_6f97c607fdcb
-- name    : P2M_PositivityTheory_LocInh__B_injective_of_6f97c607fdcb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:51:25.926774+00:00
-- url     : https://prove2.me/theorems/272762cd-0e89-581d-947f-3cd27c2d07ce
-- title:
--   P2 M Positivity Theory Loc Inh  B injective of 6f97c607fdcb: P2 M Positivity Theory Loc Inh  B injective of 6f97c607fdcb
-- statement:
--   The P2 M Positivity Theory Loc Inh  B injective of 6f97c607fdcb construction uses the P2 M Positivity Theory Loc Inh  B injective of 6f97c607fdcb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/FrobAinfMapFrobenius.lean#L109-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/FrobAinfMapFrobenius.lean#L109-L111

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

theorem P2M_PositivityTheory_LocInh__B_injective_of_6f97c607fdcb (h : Function.Injective (ACris.phi ℂ_[l] l)) :
    Function.Injective (Per6.φB l) := by sorry

alias «PositivityTheory».«LocInh».«φB_injective_of» := P2M_PositivityTheory_LocInh__B_injective_of_6f97c607fdcb
