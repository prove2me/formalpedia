-- Prove2me | Theorems.hex_05.hex_55.Thm_CrystallineSemistableComparison_E_pull_smul_cls
-- name    : CrystallineSemistableComparison.E.pull_smul_cls
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T20:38:57.711454+00:00
-- url     : https://prove2.me/theorems/0555ab6f-e308-5391-bdc8-203a6e22ef7d
-- title:
--   E: pull smul cls
-- statement:
--   The E construction uses the pull smul cls property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/KummerCupProducts/FirstChernClassFamily.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/KummerCupProducts/FirstChernClassFamily.lean#L13-L18

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_96.hex_ac.Def_BuildAid_D2
import Definitions.hex_b4.hex_48.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernClassFamily
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.E
open CH GlobalTheory.EtC

theorem CrystallineSemistableComparison.E.pull_smul_cls {R' : Type} [CommRing R'] {C C' : Type 1} [Category.{0} C] [Category.{0} C']
    {F : C ⥤ ModuleCat.{0} R'} (G : C' ⥤ C) (t : R') (y : CH.H F 2)
    (z : Cn (G ⋙ F) 2) (hz : d (G ⋙ F) 2 z = 0) (h : (Mor.restrict F G).pull 2 y = (cx (G ⋙ F)).cls z hz) :
    ∃ hz' : d (G ⋙ F) 2 (t • z) = 0, (cx (G ⋙ F)).cls (t • z) hz' = (Mor.restrict F G).pull 2 (t • y) := by sorry
