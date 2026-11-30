-- Prove2me | Theorems.hex_0c.hex_d4.Thm_P2M_GroundTheory_ProfCoh_cohomologyMapAlong_comp_homologyMap_cochainsComplex__10ee7ad3b56e
-- name    : P2M_GroundTheory_ProfCoh_cohomologyMapAlong_comp_homologyMap_cochainsComplex__10ee7ad3b56e
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:22:35.308573+00:00
-- url     : https://prove2.me/theorems/0cd4f417-c36e-5270-b286-ac25cafdf185
-- title:
--   P2 M Ground Theory Prof Coh cohomology Map Along comp homology Map cochains Complex  10ee7ad3b56e: P2 M Ground Theory Prof Coh cohomology Map Along comp homology Map cochains Complex  10ee7ad3b56e
-- statement:
--   The P2 M Ground Theory Prof Coh cohomology Map Along comp homology Map cochains Complex  10ee7ad3b56e construction uses the P2 M Ground Theory Prof Coh cohomology Map Along comp homology Map cochains Complex  10ee7ad3b56e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CohomologyFunctoriality.lean#L162-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CohomologyFunctoriality.lean#L162-L170

import Mathlib
import Definitions.hex_a7.hex_08.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains
import Definitions.hex_3c.hex_0f.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality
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
variable [IsTopologicalGroup G] [IsTopologicalGroup H] [IsTopologicalGroup K]
variable {A : Rep.{u} k G} {B : Rep.{u} k H} [IsDiscreteRep A] [IsDiscreteRep B]
  (φ : H →* G) (hφ : Continuous φ) (f : Rep.res φ A ⟶ B)

theorem P2M_GroundTheory_ProfCoh_cohomologyMapAlong_comp_homologyMap_cochainsComplex__10ee7ad3b56e (n : ℕ) :
    cohomologyMapAlong φ hφ f n ≫ (HomologicalComplex.homologyMap (cochainsComplexι B) n :
        cohomology B n ⟶ groupCohomology B n) =
      (HomologicalComplex.homologyMap (cochainsComplexι A) n :
        cohomology A n ⟶ groupCohomology A n) ≫ groupCohomology.map φ f n := by sorry

alias «GroundTheory».«ProfCoh».«cohomologyMapAlong_comp_homologyMap_cochainsComplexι» := P2M_GroundTheory_ProfCoh_cohomologyMapAlong_comp_homologyMap_cochainsComplex__10ee7ad3b56e
