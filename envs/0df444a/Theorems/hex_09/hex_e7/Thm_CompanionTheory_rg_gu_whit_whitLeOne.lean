-- Prove2me | Theorems.hex_09.hex_e7.Thm_CompanionTheory_rg_gu_whit_whitLeOne
-- name    : CompanionTheory.rg.gu.whit.whitLeOne
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:16:49.691442+00:00
-- url     : https://prove2.me/theorems/09e749a0-f742-5b87-97a0-1ed31daae6d4
-- title:
--   whit: whit Le One
-- statement:
--   The whit construction uses the whit Le One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/GeneralUnitaryRepresentations/WhittakerModels/WhitCuspOfSegCuspGeneric.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/GeneralUnitaryRepresentations/WhittakerModels/WhitCuspOfSegCuspGeneric.lean#L14-L16

import Mathlib
import Definitions.hex_6e.hex_c7.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_WhittakerModels_WhitLeOneOfDict
import Definitions.hex_50.hex_09.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_WhittakerModels_UnipBEqUnipotent
import Definitions.hex_71.hex_e3.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_WhittakerModels_RankDual
import Definitions.hex_e7.hex_1f.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_WhittakerModels_WhitCuspOfSegCuspGeneric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL
open CompanionTheory CompanionTheory.rg CompanionTheory.rg.gu CompanionTheory.rg.gu.whit
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem CompanionTheory.rg.gu.whit.whitLeOne : GlobalTheory.BZMir.Whit.WhitLeOne k := by sorry
