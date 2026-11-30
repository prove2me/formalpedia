-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.AddBlock.exists_den
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:43:32.649871+00:00
-- url     : https://prove2.me/submissions/b5f13e83-2a04-4ec1-bc93-50ae336aa170

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_0b.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsProductRefinement
import Theorems.hex_33.hex_a4.Thm_GlobalTheory_CompanionTheory_Ar_AddBlock_genMap_germ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.AddBlock
open TopologicalSpace Opposite
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X)
variable {ξ}
namespace GlobalTheory.CompanionTheory.Ar.AddBlock
theorem _root_.solution {U : X.Opens} (hU : IsAffineOpen U) (hV : genPt ξ ∈ U)
    (p : Cpt ξ) (hp : p.1 ∈ U) (a : Ω) (ha : a ∈ regAt ξ p) :
    ∃ f g : Γ(X, U), p.1 ∈ X.basicOpen g ∧ val ξ U hV g * a = val ξ U hV f := by
  obtain ⟨t, rfl⟩ := ha
  let _ := X.presheaf.algebra_section_stalk ⟨p.1, hp⟩
  have hl := hU.isLocalization_stalk ⟨p.1, hp⟩
  obtain ⟨⟨f, g⟩, h⟩ := IsLocalization.surj (hU.primeIdealOf ⟨p.1, hp⟩).asIdeal.primeCompl t
  have hu : IsUnit (X.presheaf.germ U p.1 hp g.1) :=
    IsLocalization.map_units (X.presheaf.stalk p.1) g
  refine ⟨f, g.1, (X.mem_basicOpen g.1 p.1 hp).2 hu, ?_⟩
  rw [← genMap_germ ξ U hV p hp, ← genMap_germ ξ U hV p hp, ← map_mul]
  congr 1
  rw [mul_comm]
  exact h
end GlobalTheory.CompanionTheory.Ar.AddBlock
