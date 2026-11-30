-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.AddBlock.exists_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:09:30.356573+00:00
-- url     : https://prove2.me/submissions/31cc769a-f001-4731-a88e-67399ca444c4

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_0b.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsProductRefinement
import Theorems.hex_d9.hex_4c.Thm_GlobalTheory_CompanionTheory_Ar_AddBlock_val_res
import Theorems.hex_92.hex_49.Thm_GlobalTheory_CompanionTheory_Ar_AddBlock_exists_val_eq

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
theorem _root_.solution {U : X.Opens} (hgen : IsCptGen ξ) (hU : IsAffineOpen U) (hV : genPt ξ ∈ U)
    (hcl : ∀ q ∈ U, genPt ξ ⤳ q) (g : Γ(X, U)) (hg : genPt ξ ∈ X.basicOpen g) (a : Ω)
    (ha : ∀ p : Cpt ξ, p.1 ∈ X.basicOpen g → a ∈ regAt ξ p) :
    ∃ (N : ℕ) (f : Γ(X, U)), val ξ U hV g ^ N * a = val ξ U hV f := by
  obtain ⟨b, rfl⟩ := exists_val_eq hgen (X.basicOpen g) hg
    (fun q hq => hcl q (X.basicOpen_le g hq)) a ha
  let _ := hU.isLocalization_basicOpen g
  obtain ⟨N, f, h⟩ := IsLocalization.Away.surj g b
  refine ⟨N, f, ?_⟩
  have e : ∀ r : Γ(X, U), val ξ (X.basicOpen g) hg (algebraMap Γ(X, U) Γ(X, X.basicOpen g) r)
      = val ξ U hV r := fun r => val_res ξ (X.basicOpen_le g) hg r
  rw [← e g, ← e f, ← h, map_mul, map_pow, mul_comm]
end GlobalTheory.CompanionTheory.Ar.AddBlock
