-- Prove2me | Theorems.hex_26.hex_c7.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id_eq_cohomologyMap
-- name    : GroundTheory.ProfCoh.cohomologyMapAlong_id_eq_cohomologyMap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T08:58:32.334342+00:00
-- url     : https://prove2.me/theorems/26c7ffe0-324f-581e-93f5-8bca32553042
-- title:
--   Prof Coh: cohomology Map Along id eq cohomology Map
-- statement:
--   The Prof Coh construction uses the cohomology Map Along id eq cohomology Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CohomologyFunctoriality/Naturality.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CohomologyFunctoriality/Naturality.lean#L23-L26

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
variable {A B : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B]

theorem GroundTheory.ProfCoh.cohomologyMapAlong_id_eq_cohomologyMap (f : A ⟶ B) (n : ℕ) :
    cohomologyMapAlong (MonoidHom.id G) continuous_id f n = cohomologyMap f n := by sorry
