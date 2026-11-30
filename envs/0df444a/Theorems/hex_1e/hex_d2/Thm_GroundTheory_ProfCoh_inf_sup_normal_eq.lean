-- Prove2me | Theorems.hex_1e.hex_d2.Thm_GroundTheory_ProfCoh_inf_sup_normal_eq
-- name    : GroundTheory.ProfCoh.inf_sup_normal_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-24T23:51:36.355171+00:00
-- url     : https://prove2.me/theorems/1ed261fd-1248-4dba-9bdf-7d49d17dcc8b
-- title:
--   Prof Coh: inf sup normal eq
-- statement:
--   The Prof Coh construction uses the inf sup normal eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/OfNatRelIndexSupAntitone.lean#L12-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/OfNatRelIndexSupAntitone.lean#L12-L20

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

theorem GroundTheory.ProfCoh.inf_sup_normal_eq {X H U : Subgroup G} [U.Normal] (hUX : U ≤ X) :
    X ⊓ (H ⊔ U) = (X ⊓ H) ⊔ U := by sorry
