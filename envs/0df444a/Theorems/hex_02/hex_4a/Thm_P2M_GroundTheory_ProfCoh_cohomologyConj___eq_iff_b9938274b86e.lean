-- Prove2me | Theorems.hex_02.hex_4a.Thm_P2M_GroundTheory_ProfCoh_cohomologyConj___eq_iff_b9938274b86e
-- name    : P2M_GroundTheory_ProfCoh_cohomologyConj___eq_iff_b9938274b86e
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T21:29:59.275812+00:00
-- url     : https://prove2.me/theorems/024ac72d-cdf2-5362-99dc-a531985fd38b
-- title:
--   P2 M Ground Theory Prof Coh cohomology Conj   eq iff b9938274b86e: P2 M Ground Theory Prof Coh cohomology Conj   eq iff b9938274b86e
-- statement:
--   The P2 M Ground Theory Prof Coh cohomology Conj   eq iff b9938274b86e construction uses the P2 M Ground Theory Prof Coh cohomology Conj   eq iff b9938274b86e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/InflationRestriction/CohomologyResMemCohomologyConjInvariants.lean#L97-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/InflationRestriction/CohomologyResMemCohomologyConjInvariants.lean#L97-L114

import Mathlib
import Definitions.hex_b2.hex_87.Def_GroundTheory_TateCohomology_ConjAction
import Definitions.hex_8b.hex_20.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_DegreeOne
import Definitions.hex_13.hex_9f.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_CohomologyResMemCohomologyConjInvariants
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
open CategoryTheory groupCohomology
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (A : Rep.{u} k G) [IsDiscreteRep A] (N : Subgroup G) [N.Normal]

theorem P2M_GroundTheory_ProfCoh_cohomologyConj___eq_iff_b9938274b86e (z : _root_.GroundTheory.ProfCoh.cocycles (Rep.res N.subtype A) 1) (g : G) :
    (cohomologyConj A N 1 g).hom ((cohomologyπ _ 1).hom z) = (cohomologyπ _ 1).hom z ↔
      ∃ a : A, ∀ n : N, A.ρ g (cocycleOneApply A N z (GroundTheory.GroupCoh.conjHom N g n)) -
        cocycleOneApply A N z n = A.ρ n a - a := by sorry

alias «GroundTheory».«ProfCoh».«cohomologyConj_π_eq_iff» := P2M_GroundTheory_ProfCoh_cohomologyConj___eq_iff_b9938274b86e
