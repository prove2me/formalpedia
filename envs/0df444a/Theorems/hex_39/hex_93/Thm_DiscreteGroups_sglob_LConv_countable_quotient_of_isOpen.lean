-- Prove2me | Theorems.hex_39.hex_93.Thm_DiscreteGroups_sglob_LConv_countable_quotient_of_isOpen
-- name    : DiscreteGroups.sglob.LConv.countable_quotient_of_isOpen
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:18:27.517141+00:00
-- url     : https://prove2.me/theorems/39934cbe-3052-59f2-bbd9-b006941114ba
-- title:
--   LConv: countable quotient of is Open
-- statement:
--   The LConv construction uses the countable quotient of is Open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvUnitOf.lean#L10-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvUnitOf.lean#L10-L18

import Mathlib
import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_cc.hex_fb.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvUnitOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConv

theorem DiscreteGroups.sglob.LConv.countable_quotient_of_isOpen {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace.SeparableSpace G] (K : Subgroup G) (hK : IsOpen (K : Set G)) : Countable (G ⧸ K) := by sorry
