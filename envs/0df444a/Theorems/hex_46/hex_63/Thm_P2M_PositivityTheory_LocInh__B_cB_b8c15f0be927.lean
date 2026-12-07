-- Prove2me | Theorems.hex_46.hex_63.Thm_P2M_PositivityTheory_LocInh__B_cB_b8c15f0be927
-- name    : P2M_PositivityTheory_LocInh__B_cB_b8c15f0be927
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T00:39:08.161114+00:00
-- url     : https://prove2.me/theorems/4663d33c-ced5-5de5-9495-7c65d6fccbdc
-- title:
--   P2 M Positivity Theory Loc Inh  B c B b8c15f0be927: P2 M Positivity Theory Loc Inh  B c B b8c15f0be927
-- statement:
--   The P2 M Positivity Theory Loc Inh  B c B b8c15f0be927 construction uses the P2 M Positivity Theory Loc Inh  B c B b8c15f0be927 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/ExistsMapEqOfPowMul.lean#L189-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/ExistsMapEqOfPowMul.lean#L189-L192

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_09.hex_f1.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InstCommRingBcris
import Definitions.hex_f6.hex_b9.Def_GroundTheory_PAdicHodge_BCrisPlusInvariants
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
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
variable (l : ℕ) [Fact l.Prime]
local notation "Acris" => ACris.ACris ℂ_[l] l
variable {l}

theorem P2M_PositivityTheory_LocInh__B_cB_b8c15f0be927 (g : GQ l) (x : Acris) :
    Per6.σB g (Per6.cB l x) = Per6.cB l (ACris.galCris (Per6.toBot g) x) := by sorry

alias «PositivityTheory».«LocInh».«σB_cB» := P2M_PositivityTheory_LocInh__B_cB_b8c15f0be927
