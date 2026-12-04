-- Prove2me | Theorems.hex_00.hex_7b.Thm_GroundTheory_ProfCoh_levelRestrict_levelRestrict
-- name    : GroundTheory.ProfCoh.levelRestrict_levelRestrict
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:42:47.848614+00:00
-- url     : https://prove2.me/theorems/007bc7ea-6656-596c-b70c-ebb86685e5ec
-- title:
--   Prof Coh: level Restrict level Restrict
-- statement:
--   The Prof Coh construction uses the level Restrict level Restrict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleLimits/LevelsTrans.lean#L16-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleLimits/LevelsTrans.lean#L16-L24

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

theorem GroundTheory.ProfCoh.levelRestrict_levelRestrict (τ : M.1 ≃ₐ[K.1] M.1) :
    levelRestrict K F E (levelRestrict K E M τ) = levelRestrict K F M τ := by sorry
