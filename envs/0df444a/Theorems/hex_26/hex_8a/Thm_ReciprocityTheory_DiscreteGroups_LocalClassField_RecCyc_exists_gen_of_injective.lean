-- Prove2me | Theorems.hex_26.hex_8a.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_RecCyc_exists_gen_of_injective
-- name    : ReciprocityTheory.DiscreteGroups.LocalClassField.RecCyc.exists_gen_of_injective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:32:02.98013+00:00
-- url     : https://prove2.me/theorems/268a7508-5ea4-56c6-b59e-2581280ae3db
-- title:
--   Rec Cyc: exists gen of injective
-- statement:
--   The Rec Cyc construction uses the exists gen of injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/RecCyclicB.lean#L34-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/RecCyclicB.lean#L34-L43

import Mathlib
import Definitions.hex_3d.hex_b6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecCyclicA
import Definitions.hex_09.hex_01.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecCyclicB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField ReciprocityTheory.DiscreteGroups.LocalClassField.RecCyc
open _root_.Neutral.B1 ReciprocityTheory.Coh Function

theorem ReciprocityTheory.DiscreteGroups.LocalClassField.RecCyc.exists_gen_of_injective {G : Type} [Group G] [Finite G] (f : Additive G →+ QZ) (hf : Injective f) :
    ∃ g₀ : G, ∀ g, g ∈ Subgroup.zpowers g₀ := by sorry
