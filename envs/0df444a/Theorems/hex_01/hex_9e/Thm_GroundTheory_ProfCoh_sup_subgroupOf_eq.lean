-- Prove2me | Theorems.hex_01.hex_9e.Thm_GroundTheory_ProfCoh_sup_subgroupOf_eq
-- name    : GroundTheory.ProfCoh.sup_subgroupOf_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T23:51:04.62527+00:00
-- url     : https://prove2.me/theorems/019ee235-fc1b-4e05-8e47-0ed50f842b0a
-- title:
--   Prof Coh: sup subgroup Of eq
-- statement:
--   The Prof Coh construction uses the sup subgroup Of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/OfNatRelIndexSupAntitone.lean#L39-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/OfNatRelIndexSupAntitone.lean#L39-L52

import Mathlib
import Definitions.hex_02.hex_a0.Def_GroundTheory_ProfiniteCohomology_OpenNormal
import Definitions.hex_9f.hex_8c.Def_GroundTheory_ProfiniteCohomology_Supernatural
import Definitions.hex_d8.hex_ef.Def_GroundTheory_ProfiniteCohomology_OfNatRelIndexSupAntitone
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
open Topology
variable {G : Type*} [Group G]

theorem GroundTheory.ProfCoh.sup_subgroupOf_eq {K H U : Subgroup G} [U.Normal] (hKH : K ≤ H) :
    (K ⊔ U).subgroupOf H = K.subgroupOf H ⊔ U.subgroupOf H := by sorry
