-- Prove2me | Theorems.hex_29.hex_3d.Thm_P2M_GroundTheory_ProfCoh_homology__surjective_f0458ff33caf
-- name    : P2M_GroundTheory_ProfCoh_homology__surjective_f0458ff33caf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:19:43.264048+00:00
-- url     : https://prove2.me/theorems/293d7e75-106f-5326-ace4-6b55418425f4
-- title:
--   P2 M Ground Theory Prof Coh homology  surjective f0458ff33caf: P2 M Ground Theory Prof Coh homology  surjective f0458ff33caf
-- statement:
--   The P2 M Ground Theory Prof Coh homology  surjective f0458ff33caf construction uses the P2 M Ground Theory Prof Coh homology  surjective f0458ff33caf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/InflationRestriction/DegreeOne.lean#L29-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/InflationRestriction/DegreeOne.lean#L29-L30

import Mathlib
import Definitions.hex_5e.hex_33.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality_Naturality
import Definitions.hex_85.hex_b9.Def_GroundTheory_ProfiniteCohomology_FilteredHomology
import Definitions.hex_8b.hex_20.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_DegreeOne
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
open CategoryTheory Limits groupCohomology
universe u
variable {R : Type u} [Ring R] (K : CochainComplex (ModuleCat.{u} R) ℕ)

theorem P2M_GroundTheory_ProfCoh_homology__surjective_f0458ff33caf (n : ℕ) : Function.Surjective (K.homologyπ n).hom := by sorry

alias «GroundTheory».«ProfCoh».«homologyπ_surjective» := P2M_GroundTheory_ProfCoh_homology__surjective_f0458ff33caf
