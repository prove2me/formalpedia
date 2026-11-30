-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.lattices_agree_of_height_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:06:29.306386+00:00
-- url     : https://prove2.me/submissions/4601b22e-c5f6-4b98-8a82-33b70a7a773a

import Mathlib
import Definitions.hex_51.hex_55.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_QuadraticCharacterPrescribedPlaces
import Definitions.hex_fa.hex_31.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtFractionNoetherianClosedStatement
import Definitions.hex_e0.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsPointLocalizationPrimeStatement
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_a8.hex_01.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_LatticesAgreeOfHeightOne
import Theorems.hex_03.hex_6c.Thm_PositivityTheory_UnitarySelfGeneration_latagree_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
open scoped CategoryTheory.Obj
open PositivityTheory PositivityTheory.UnitarySelfGeneration
namespace PositivityTheory.UnitarySelfGeneration
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) [IsLocallyNoetherian X], IsCptGen ξ → ∀ (T : Set (Cpt ξ)), (∀ p ∈ T, ∀ q : Cpt ξ, q.1 ⤳ p.1 → q ∈ T) → (∀ p ∈ T, IsIntegrallyClosed (X.presheaf.stalk p.1)) → ∀ (E : Type) [AddCommGroup E] [Module Ω E] (L L' : Lat ξ E) (r : ℕ) (V : Submodule Ω E), L.IsVBOn T r V → L'.IsVBOn T r V → (∀ p ∈ T, ringKrullDim (X.presheaf.stalk p.1) = 1 → L p = L' p) → ∀ p ∈ T, L p = L' p := by
  intro X Ω _ ξ _ hξ T hT hn E _ _ L L' r V hL hL' h1 p hp
  exact le_antisymm
    (latagree_le X Ω ξ hξ T hT hn E L' L r V hL' hL (fun p hp h => (h1 p hp h).symm) p hp)
    (latagree_le X Ω ξ hξ T hT hn E L L' r V hL hL' h1 p hp)
end PositivityTheory.UnitarySelfGeneration
