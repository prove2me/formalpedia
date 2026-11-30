-- Prove2me | Theorems.hex_09.hex_57.Thm_GroundTheory_ProfCoh_mem_mackeySubgroup
-- name    : GroundTheory.ProfCoh.mem_mackeySubgroup
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:51:06.008771+00:00
-- url     : https://prove2.me/theorems/09573003-668e-5695-aff7-0a3ade22ca88
-- title:
--   Prof Coh: mem mackey Subgroup
-- statement:
--   The Prof Coh construction uses the mem mackey Subgroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/MackeyDefs.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/MackeyDefs.lean#L21-L23

import Mathlib
import Definitions.hex_df.hex_1d.Def_GroundTheory_ProfiniteCohomology_ShapiroDefs
import Definitions.hex_b0.hex_a0.Def_GroundTheory_ProfiniteCohomology_MackeyDefs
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
open CategoryTheory
universe u
variable {k G H : Type u} [CommRing k] [Group G] [Group H]
variable (U : Subgroup G) (ι : H →* G)

theorem GroundTheory.ProfCoh.mem_mackeySubgroup (x : G) (h : H) :
    h ∈ mackeySubgroup U ι x ↔ x * ι h * x⁻¹ ∈ U := by sorry
