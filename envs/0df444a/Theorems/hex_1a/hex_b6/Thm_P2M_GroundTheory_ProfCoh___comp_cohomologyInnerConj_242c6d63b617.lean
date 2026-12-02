-- Prove2me | Theorems.hex_1a.hex_b6.Thm_P2M_GroundTheory_ProfCoh___comp_cohomologyInnerConj_242c6d63b617
-- name    : P2M_GroundTheory_ProfCoh___comp_cohomologyInnerConj_242c6d63b617
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T09:38:01.486689+00:00
-- url     : https://prove2.me/theorems/1ab6e76e-0346-5ee7-ad04-2a6130b2aa57
-- title:
--   P2 M Ground Theory Prof Coh   comp cohomology Inner Conj 242c6d63b617: P2 M Ground Theory Prof Coh   comp cohomology Inner Conj 242c6d63b617
-- statement:
--   The P2 M Ground Theory Prof Coh   comp cohomology Inner Conj 242c6d63b617 construction uses the P2 M Ground Theory Prof Coh   comp cohomology Inner Conj 242c6d63b617 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalEulerCharacteristic/InnerConj.lean#L66-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalEulerCharacteristic/InnerConj.lean#L66-L71

import Mathlib
import Definitions.hex_7f.hex_41.Def_GroundTheory_ProfiniteCohomology_CoinducedModules_CohomologyCoindCokernelIsoHom
import Definitions.hex_e7.hex_8b.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality_QuotientToInvariantsFunctorPreservesZeroMorphism
import Definitions.hex_13.hex_9f.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_CohomologyResMemCohomologyConjInvariants
import Definitions.hex_22.hex_eb.Def_GroundTheory_ProfiniteCohomology_ClassFormations_IsIsoCohomologyMapAlongResSubgroupOfHom
import Definitions.hex_7c.hex_b2.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_InnerConj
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
variable {k Γ : Type u} [CommRing k] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]

theorem P2M_GroundTheory_ProfCoh___comp_cohomologyInnerConj_242c6d63b617 {S : ShortComplex (Rep.{u} k Γ)} [IsDiscreteRep S.X₁]
    [IsDiscreteRep S.X₂] [IsDiscreteRep S.X₃] (hS : S.ShortExact) (i j : ℕ) (hij : i + 1 = j)
    (g : Γ) :
    δ hS i j hij ≫ cohomologyInnerConj S.X₁ j g = cohomologyInnerConj S.X₃ i g ≫ δ hS i j hij := by sorry

alias «GroundTheory».«ProfCoh».«δ_comp_cohomologyInnerConj» := P2M_GroundTheory_ProfCoh___comp_cohomologyInnerConj_242c6d63b617
