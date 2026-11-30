-- Prove2me | Theorems.hex_45.hex_a0.Thm_GroundTheory_ProfCoh_cohomologyResLE_apply_eq_zero_iff
-- name    : GroundTheory.ProfCoh.cohomologyResLE_apply_eq_zero_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:50:31.649174+00:00
-- url     : https://prove2.me/theorems/45a01d3f-dfaa-57b1-8164-b4f400a2988f
-- title:
--   Prof Coh: cohomology Res LE apply eq zero iff
-- statement:
--   The Prof Coh construction uses the cohomology Res LE apply eq zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/IsIsoCohomologyMapAlongResSubgroupOfHom.lean#L150-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/IsIsoCohomologyMapAlongResSubgroupOfHom.lean#L150-L157

import Mathlib
import Definitions.hex_59.hex_9b.Def_GroundTheory_ProfiniteCohomology_ClassFormationDefs
import Definitions.hex_22.hex_eb.Def_GroundTheory_ProfiniteCohomology_ClassFormations_IsIsoCohomologyMapAlongResSubgroupOfHom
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
variable {k G H K : Type u} [CommRing k] [Group G] [Group H] [Group K]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace K]
  [IsTopologicalGroup G] [IsTopologicalGroup H] [IsTopologicalGroup K]
variable {U V : Subgroup G} (h : V ≤ U)
variable (A : Rep.{u} k G)
variable [IsDiscreteRep A]

theorem GroundTheory.ProfCoh.cohomologyResLE_apply_eq_zero_iff (n : ℕ) (x : cohomology (Rep.res U.subtype A) n) :
    (cohomologyResLE A h n).hom x = 0 ↔
      (cohomologyRes (Rep.res U.subtype A) (V.subgroupOf U) n).hom x = 0 := by sorry
