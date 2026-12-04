-- Prove2me | Theorems.hex_0f.hex_42.Thm_GroundTheory_ProfCoh_exists_openSubgroup_subgroupOf_eq
-- name    : GroundTheory.ProfCoh.exists_openSubgroup_subgroupOf_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T13:48:51.469027+00:00
-- url     : https://prove2.me/theorems/0f421ad0-3f56-5948-b2c8-ef675c9a4ce8
-- title:
--   Prof Coh: exists open Subgroup subgroup Of eq
-- statement:
--   The Prof Coh construction uses the exists open Subgroup subgroup Of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/FiniteVanishing/FormationThree.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/FiniteVanishing/FormationThree.lean#L19-L24

import Mathlib
import Definitions.hex_73.hex_7a.Def_GroundTheory_ProfiniteCohomology_ClassFormations
import Definitions.hex_af.hex_8d.Def_GroundTheory_ProfiniteCohomology_Colimit
import Definitions.hex_df.hex_1d.Def_GroundTheory_ProfiniteCohomology_ShapiroDefs
import Definitions.hex_c3.hex_80.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_FiniteVanishing_TateThree
import Definitions.hex_72.hex_6f.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_FiniteVanishing_FormationThree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]
omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

theorem GroundTheory.ProfCoh.exists_openSubgroup_subgroupOf_eq (U : OpenSubgroup G) (N : Subgroup (U : Subgroup G))
    (hN : IsOpen (N : Set (U : Subgroup G))) :
    ∃ V : OpenSubgroup G, V ≤ U ∧ (V : Subgroup G).subgroupOf U = N := by sorry
