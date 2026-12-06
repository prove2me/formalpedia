-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.BaseZ.emb_sheet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T18:44:59.192497+00:00
-- url     : https://prove2.me/submissions/245dfb3b-31e2-4ecc-87b0-a77b0b613633

import Mathlib
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Definitions.hex_84.hex_66.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_SheetUnsheet
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BaseZ
variable {k : Type} [CommRing k] {X : Scheme.{0}}
namespace GlobalTheory.CompanionTheory.Ar.BaseZ
theorem _root_.solution {p : X ⟶ Sp k} {σ : k →+* ℂ} (t : X ⟶ Sp ℤ) (τ : ℤ →+* ℂ) (y : CxPts p σ) :
    emb p (sheet t τ y) = σ := by
  have h : y.1 ≫ p = Spec.map (CommRingCat.ofHom σ) := y.2
  show (Spec.preimage (y.1 ≫ p)).hom = σ
  rw [h, Spec.preimage_map]
  rfl
end GlobalTheory.CompanionTheory.Ar.BaseZ
