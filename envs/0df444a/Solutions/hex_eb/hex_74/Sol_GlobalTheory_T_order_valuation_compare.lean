-- Prove2me | solution 1 for GlobalTheory.T.order_valuation_compare
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:27:47.569203+00:00
-- url     : https://prove2.me/submissions/91fb1710-d255-4f1b-9dd0-d6c498418c14

import Mathlib
import Definitions.hex_7a.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_OrderValuationCompare
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_ed.hex_da.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_OrderValuationCompareStatement
import Theorems.hex_e8.hex_49.Thm_GlobalTheory_CompanionTheory_Ar_Flat_z_value_of_order


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (L : Lat ξ Ω) (σ ϖ : Ω) (M : ℕ) (a : ℤ) (V C : Type) [CommRing V] [IsLocalRing V] [Field C] [Algebra V C] (z : Spec (CommRingCat.of V) ⟶ X) (h : genPt ξ ⤳ centre z) (e : Ω) (γ π : C), IsCptGen ξ → OrderAt L σ ϖ M a ⟨centre z, h⟩ → L.IsGenAt ⟨centre z, h⟩ e → ValAt ξ (Spec.map (CommRingCat.ofHom (algebraMap V C)) ≫ z) (σ / e) γ → ValAt ξ (Spec.map (CommRingCat.ofHom (algebraMap V C)) ≫ z) ϖ π → π ≠ 0 → ∃ u : Vˣ, γ ^ M = π ^ a * algebraMap V C u := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Flat.z_value_of_order | exact GlobalTheory.CompanionTheory.Ar.Flat.z_value_of_order | (intros; apply GlobalTheory.CompanionTheory.Ar.Flat.z_value_of_order <;> assumption)
end _root_.GlobalTheory.T
