-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.AddBlock.val_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T09:16:53.579945+00:00
-- url     : https://prove2.me/submissions/554d95c3-02f3-4f64-91b2-1d804d7c347b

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
namespace GlobalTheory.CompanionTheory.Ar.AddBlock
theorem _root_.solution {V V' : X.Opens} (h : V ≤ V') (hV : genPt ξ ∈ V) (f : Γ(X, V')) :
    val ξ V hV (X.presheaf.map (homOfLE h).op f) = val ξ V' (h hV) f := by
  change (Scheme.stalkClosedPointTo ξ).hom (X.presheaf.germ V _ hV (X.presheaf.map (homOfLE h).op f)) = _
  rw [TopCat.Presheaf.germ_res_apply]
  rfl
end GlobalTheory.CompanionTheory.Ar.AddBlock
