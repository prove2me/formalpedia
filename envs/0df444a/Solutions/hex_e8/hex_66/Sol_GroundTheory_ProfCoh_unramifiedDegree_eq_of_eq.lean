-- Prove2me | solution 1 for GroundTheory.ProfCoh.unramifiedDegree_eq_of_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T18:23:31.852574+00:00
-- url     : https://prove2.me/submissions/49e1a9c2-4873-47c8-8ffa-03ef8d16fbb4

import Mathlib
import Definitions.hex_2d.hex_df.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_CupSymbolUnramified
import Definitions.hex_d8.hex_f3.Def_GroundTheory_LocalFields_LocalArtinBaseChange
import Definitions.hex_5d.hex_32.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_CupSymbolPrime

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
open CategoryTheory IntermediateField GroundTheory.LocalField ValuativeRel
open GroundTheory.LocalField.Abstract GroundTheory.LocalField.Abstract.ProfiniteInteger
attribute [local instance 2000] Rep.hV2 Submodule.module Submodule.Quotient.module
variable {K Ω : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω] [ValuativeExtension K Ω]
namespace GroundTheory.ProfCoh
theorem _root_.solution {E₁ E₂ : IntermediateField K Ω} [FiniteDimensional K E₁]
    [FiniteDimensional K E₂] (h : E₁ = E₂) (g₁ : Gal(Ω/E₁)) (g₂ : Gal(Ω/E₂)) (hg : ∀ y, g₁ y = g₂ y) :
    unramifiedDegree E₁ Ω g₁ = unramifiedDegree E₂ Ω g₂ := by
  subst h
  congr 1
  exact AlgEquiv.ext hg
end GroundTheory.ProfCoh
