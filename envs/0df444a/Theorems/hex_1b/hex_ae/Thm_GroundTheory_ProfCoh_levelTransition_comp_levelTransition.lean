-- Prove2me | Theorems.hex_1b.hex_ae.Thm_GroundTheory_ProfCoh_levelTransition_comp_levelTransition
-- name    : GroundTheory.ProfCoh.levelTransition_comp_levelTransition
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:43:15.265947+00:00
-- url     : https://prove2.me/theorems/1bae5e27-5f6c-55a4-a744-4fac9b3a249b
-- title:
--   Prof Coh: level Transition comp level Transition
-- statement:
--   The Prof Coh construction uses the level Transition comp level Transition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleLimits/LevelsTrans.lean#L28-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleLimits/LevelsTrans.lean#L28-L42

import Mathlib
import Definitions.hex_72.hex_1e.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_Levels
import Definitions.hex_e5.hex_c9.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_LevelsTrans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory NumberField IntermediateField GroundTheory.Global GroundTheory.Global.AdeleBaseChange
  FiniteSubfield IdeleLimit
noncomputable section
variable {K F E M : FiniteSubfield} [Fact (K ≤ F)] [Fact (K ≤ E)] [Fact (K ≤ M)] [Fact (F ≤ E)]
  [Fact (E ≤ M)] [Fact (F ≤ M)] [F.1.fixingSubgroup.Normal] [E.1.fixingSubgroup.Normal]
  [M.1.fixingSubgroup.Normal]
set_option maxHeartbeats 2000000

theorem GroundTheory.ProfCoh.levelTransition_comp_levelTransition (n : ℕ) :
    levelTransition K F E n ≫ levelTransition K E M n = levelTransition K F M n := by sorry
