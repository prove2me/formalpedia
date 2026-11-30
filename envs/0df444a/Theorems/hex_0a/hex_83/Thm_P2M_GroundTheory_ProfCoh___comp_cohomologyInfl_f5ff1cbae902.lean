-- Prove2me | Theorems.hex_0a.hex_83.Thm_P2M_GroundTheory_ProfCoh___comp_cohomologyInfl_f5ff1cbae902
-- name    : P2M_GroundTheory_ProfCoh___comp_cohomologyInfl_f5ff1cbae902
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:38:47.54748+00:00
-- url     : https://prove2.me/theorems/0a8338ca-1a93-5097-9106-3ca86f92ad82
-- title:
--   P2 M Ground Theory Prof Coh   comp cohomology Infl f5ff1cbae902: P2 M Ground Theory Prof Coh   comp cohomology Infl f5ff1cbae902
-- statement:
--   The P2 M Ground Theory Prof Coh   comp cohomology Infl f5ff1cbae902 construction uses the P2 M Ground Theory Prof Coh   comp cohomology Infl f5ff1cbae902 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CohomologyFunctoriality/QuotientToInvariantsFunctorPreservesZeroMorphism.lean#L116-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CohomologyFunctoriality/QuotientToInvariantsFunctorPreservesZeroMorphism.lean#L116-L121

import Mathlib
import Definitions.hex_3c.hex_0f.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality
import Definitions.hex_01.hex_80.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_LongExactSequence
import Definitions.hex_e7.hex_8b.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality_QuotientToInvariantsFunctorPreservesZeroMorphism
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
variable {k G H : Type u} [CommRing k] [Group G] [Group H] [TopologicalSpace G]
  [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
variable (X : ShortComplex (Rep.{u} k G)) [IsDiscreteRep X.X₁] [IsDiscreteRep X.X₂]
  [IsDiscreteRep X.X₃] (N : Subgroup G) [N.Normal]
variable {X}

theorem P2M_GroundTheory_ProfCoh___comp_cohomologyInfl_f5ff1cbae902 (hX : X.ShortExact)
    (hXN : (X.map (Rep.quotientToInvariantsFunctor k N)).ShortExact) (i j : ℕ)
    (hij : i + 1 = j) :
    δ hXN i j hij ≫ cohomologyInfl X.X₁ N j = cohomologyInfl X.X₃ N i ≫ δ hX i j hij := by sorry

alias «GroundTheory».«ProfCoh».«δ_comp_cohomologyInfl» := P2M_GroundTheory_ProfCoh___comp_cohomologyInfl_f5ff1cbae902
