-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.AddBlock.exists_denom_of_trace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T09:20:11.234817+00:00
-- url     : https://prove2.me/submissions/04de17ce-25da-4577-a133-044d496ceef7

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_0b.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsProductRefinement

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
variable {κ' : Type} (U : X.Opens) (hξ : genPt ξ ∈ U) (s : κ' → Ω) (i : κ')
variable {U hξ s i}
namespace GlobalTheory.CompanionTheory.Ar.AddBlock
theorem _root_.solution (hsi : s i ≠ 0) {f : Γ(X, U)} (hf : f ∈ trace U hξ s) :
    ∃ (a : Γ(X, U)) (j : κ'), a ∈ denoms U hξ s i ∧ val ξ U hξ f = val ξ U hξ a * (s j / s i) := by
  obtain ⟨h, j, hh, hv⟩ := hf
  obtain ⟨a, ha⟩ := hh i
  refine ⟨a, j, fun l => ?_, ?_⟩
  · obtain ⟨e, he⟩ := hh l
    refine ⟨e, ?_⟩
    rw [← ha, ← he]
    field_simp
  · rw [hv, ← ha]
    field_simp
end GlobalTheory.CompanionTheory.Ar.AddBlock
