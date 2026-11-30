-- Prove2me | Theorems.hex_04.hex_02.Thm_GroundTheory_ProfCoh_cohomologyMap_comp_cohomologyRes
-- name    : GroundTheory.ProfCoh.cohomologyMap_comp_cohomologyRes
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:18:21.523787+00:00
-- url     : https://prove2.me/theorems/040220b6-01df-59a3-9ad6-7661e448201c
-- title:
--   Prof Coh: cohomology Map comp cohomology Res
-- statement:
--   The Prof Coh construction uses the cohomology Map comp cohomology Res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CohomologyFunctoriality/Naturality.lean#L42-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CohomologyFunctoriality/Naturality.lean#L42-L47

import Mathlib
import Definitions.hex_3c.hex_0f.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality
import Definitions.hex_f0.hex_6e.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_Functoriality
import Definitions.hex_5e.hex_33.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality_Naturality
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
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (A : Rep.{u} k G) [IsDiscreteRep A]

theorem GroundTheory.ProfCoh.cohomologyMap_comp_cohomologyRes {A' : Rep.{u} k G} [IsDiscreteRep A'] (g : A ⟶ A')
    (S : Subgroup G) (n : ℕ) :
    cohomologyMap g n ≫ cohomologyRes A' S n =
      cohomologyRes A S n ≫ cohomologyMap ((Rep.resFunctor S.subtype).map g) n := by sorry
