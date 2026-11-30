-- Prove2me | Theorems.hex_35.hex_e6.Thm_GroundTheory_ProfCoh_cohomologyRes_naturality
-- name    : GroundTheory.ProfCoh.cohomologyRes_naturality
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:50:37.605875+00:00
-- url     : https://prove2.me/theorems/35e63f55-334b-5efa-881a-87333398f540
-- title:
--   Prof Coh: cohomology Res naturality
-- statement:
--   The Prof Coh construction uses the cohomology Res naturality property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CohomologyFunctoriality.lean#L187-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CohomologyFunctoriality.lean#L187-L193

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
variable (A : Rep.{u} k G) [IsDiscreteRep A]

theorem GroundTheory.ProfCoh.cohomologyRes_naturality {A' : Rep.{u} k G} [IsDiscreteRep A'] (g : A ⟶ A')
    (S : Subgroup G) (n : ℕ) :
    cohomologyMapAlong (MonoidHom.id G) continuous_id g n ≫ cohomologyRes A' S n =
      cohomologyRes A S n ≫
        cohomologyMapAlong (MonoidHom.id S) continuous_id ((Rep.resFunctor S.subtype).map g) n := by sorry
