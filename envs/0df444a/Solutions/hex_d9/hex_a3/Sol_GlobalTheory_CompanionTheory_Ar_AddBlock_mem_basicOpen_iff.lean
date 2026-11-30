-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.AddBlock.mem_basicOpen_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:08:02.886288+00:00
-- url     : https://prove2.me/submissions/d4d815ae-6087-4b4d-9c42-ce19f0e1437d

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_0b.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsProductRefinement
import Theorems.hex_33.hex_a4.Thm_GlobalTheory_CompanionTheory_Ar_AddBlock_genMap_germ
import Theorems.hex_36.hex_05.Thm_GlobalTheory_CompanionTheory_Ar_AddBlock_val_mem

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
theorem _root_.solution (hgen : IsCptGen ξ) (V : X.Opens) (hV : genPt ξ ∈ V) (f : Γ(X, V))
    (p : Cpt ξ) (hp : p.1 ∈ V) : p.1 ∈ X.basicOpen f ↔ unitAt ξ p (val ξ V hV f) := by
  rw [X.mem_basicOpen f p.1 hp]
  constructor
  · intro h
    obtain ⟨u, hu⟩ := h.exists_right_inv
    have h1 : val ξ V hV f * genMap ξ p u = 1 := by
      rw [← genMap_germ ξ V hV p hp f, ← map_mul, hu, map_one]
    have h0 : val ξ V hV f ≠ 0 := left_ne_zero_of_mul_eq_one h1
    refine ⟨h0, val_mem ξ V hV p hp f, ⟨u, ?_⟩⟩
    exact eq_inv_of_mul_eq_one_right h1
  · rintro ⟨h0, -, u, hu⟩
    refine IsUnit.of_mul_eq_one u ?_
    apply hgen.inj p
    rw [map_mul, map_one, genMap_germ ξ V hV p hp f, hu]
    exact mul_inv_cancel₀ h0
end GlobalTheory.CompanionTheory.Ar.AddBlock
