-- Prove2me | Theorems.hex_02.hex_e5.Thm_GroundTheory_ProfCoh_infRes_step
-- name    : GroundTheory.ProfCoh.infRes_step
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:52:18.486124+00:00
-- url     : https://prove2.me/theorems/02e5613c-2228-5e67-9a5c-4f4b2c8b4dc8
-- title:
--   Prof Coh: inf Res step
-- statement:
--   The Prof Coh construction uses the inf Res step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/InflationRestriction/Higher.lean#L142-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/InflationRestriction/Higher.lean#L142-L176

import Mathlib
import Definitions.hex_a3.hex_c4.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Coinduced
import Definitions.hex_8b.hex_20.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_DegreeOne
import Definitions.hex_e7.hex_8b.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality_QuotientToInvariantsFunctorPreservesZeroMorphism
import Definitions.hex_7f.hex_41.Def_GroundTheory_ProfiniteCohomology_CoinducedModules_CohomologyCoindCokernelIsoHom
import Definitions.hex_52.hex_94.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Higher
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
open CategoryTheory Limits
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [CompactSpace G] (A : Rep.{u} k G) [IsDiscreteRep A] (N : Subgroup G) [N.Normal]
variable [TotallyDisconnectedSpace G]

theorem GroundTheory.ProfCoh.infRes_step (hN : IsClosed (N : Set G)) (n : ℕ)
    (ih : ∀ (B : Rep.{u} k G) [IsDiscreteRep B],
      (∀ i, 0 < i → i < n + 1 → IsZero (cohomology (Rep.res N.subtype B) i)) →
        Mono (infResShortComplex B N n).f ∧ (infResShortComplex B N n).Exact)
    (hA : ∀ i, 0 < i → i < n + 2 → IsZero (cohomology (Rep.res N.subtype A) i)) :
    Mono (infResShortComplex A N (n + 1)).f ∧ (infResShortComplex A N (n + 1)).Exact := by sorry
