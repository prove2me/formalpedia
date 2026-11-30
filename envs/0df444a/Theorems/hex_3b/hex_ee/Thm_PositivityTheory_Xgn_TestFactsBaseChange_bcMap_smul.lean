-- Prove2me | Theorems.hex_3b.hex_ee.Thm_PositivityTheory_Xgn_TestFactsBaseChange_bcMap_smul
-- name    : PositivityTheory.Xgn.TestFactsBaseChange.bcMap_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:52:06.439478+00:00
-- url     : https://prove2.me/theorems/3bee0280-fe34-5253-adb2-7de8c842508e
-- title:
--   Test Facts Base Change: bc Map smul
-- statement:
--   The Test Facts Base Change construction uses the bc Map smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/TestFactsBaseChange.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/TestFactsBaseChange.lean#L33-L35

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_8c.hex_97.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TestFactsBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TestFactsBaseChange

theorem PositivityTheory.Xgn.TestFactsBaseChange.bcMap_smul {Ω C : Type} [Field Ω] [Field C] [Algebra Ω C] (ι : Type) (a : Ω) (x : ι → Ω) :
    bcMap Ω C ι (a • x) = algebraMap Ω C a • bcMap Ω C ι x := by sorry
