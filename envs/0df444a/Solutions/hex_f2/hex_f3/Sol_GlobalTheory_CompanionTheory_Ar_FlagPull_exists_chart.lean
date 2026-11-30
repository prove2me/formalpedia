-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagPull.exists_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:27:12.318413+00:00
-- url     : https://prove2.me/submissions/314e96de-904b-4ebf-992a-ba84b85b936f

import Mathlib
import Definitions.hex_2f.hex_db.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TwTan
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_3a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrIsGenAt
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_78.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkSpecializesBijective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagPull
variable {K K' : Type} [Fintype K] [Fintype K'] {J : K → Type} {J' : K' → Type} [∀ k, Fintype (J k)]
  [∀ k, Fintype (J' k)] {κ : K → K'} {v : (Σ k, J k) → (Σ k, J' k)}
namespace GlobalTheory.CompanionTheory.Ar.FlagPull
theorem _root_.solution (hv : AI.I1.IsBlockMap κ v) (c' : ∀ k', J' k') :
    ∃ d : ∀ k, J k, ∀ k, v ⟨k, d k⟩ = ⟨κ k, c' (κ k)⟩ := by
  have : ∀ k, ∃ dk : J k, v ⟨k, dk⟩ = ⟨κ k, c' (κ k)⟩ := by
    intro k
    obtain ⟨⟨k₀, d₀⟩, e⟩ := hv.2.2.2 ⟨κ k, c' (κ k)⟩ ⟨k, rfl⟩
    have h1 := hv.2.2.1 ⟨k₀, d₀⟩
    rw [e] at h1
    obtain rfl : k = k₀ := hv.1 h1
    exact ⟨d₀, e⟩
  choose d hd using this
  exact ⟨d, hd⟩
end GlobalTheory.CompanionTheory.Ar.FlagPull
