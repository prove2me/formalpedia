-- Prove2me | solution 1 for GroundTheory.ProfCoh.orbitShapiroIso_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:51:50.304931+00:00
-- url     : https://prove2.me/submissions/edeaaa65-8f54-4346-978d-d433e6fd509c

import Mathlib
import Definitions.hex_b1.hex_ca.Def_GroundTheory_ProfiniteCohomology_Shapiro
import Definitions.hex_26.hex_99.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_Product
import Definitions.hex_2c.hex_60.Def_GroundTheory_GlobalFields_HerbrandQuotients_CycTateNegOneOrbitEquivSymmMk
import Definitions.hex_12.hex_b2.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_IsDiscreteRepCoindStabRep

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
open CategoryTheory Limits GroundTheory.Global
universe u
variable {k G X : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MulAction G X] [MulAction.IsPretransitive G X]
  {M : X → Type u} [∀ x, AddCommGroup (M x)] [∀ x, Module k (M x)]
  {ρ : Representation k G (∀ x, M x)} (hρ : PermutesFactors ρ) {x₀ : X} (U : OpenSubgroup G)
  (hU : ∀ g, g ∈ (U : Subgroup G) ↔ g • x₀ = x₀)
  [IsDiscreteRep (Rep.of ρ)] [IsDiscreteRep (Rep.of (stabRep ρ hρ x₀ (U : Subgroup G) hU))]
namespace GroundTheory.ProfCoh
theorem _root_.solution (n : ℕ) :
    (orbitShapiroIso hρ U hU n).hom =
      cohomologyMapAlong (U : Subgroup G).subtype (continuous_subgroup_subtype _)
        (orbitProj hρ hU) n :=
  rfl
end GroundTheory.ProfCoh
