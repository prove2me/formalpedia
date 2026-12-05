-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BaseZ.emb_sheet
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:49:41.42675+00:00
-- url     : https://prove2.me/submissions/8b3007dd-ae28-4036-bc32-b6657df05eee

import Mathlib
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Definitions.hex_84.hex_66.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_SheetUnsheet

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
theorem solution {p : X ⟶ Sp k} {σ : k →+* ℂ} (t : X ⟶ Sp ℤ) (τ : ℤ →+* ℂ) (y : CxPts p σ) :
    emb p (sheet t τ y) = σ := by
  have h : y.1 ≫ p = Spec.map (CommRingCat.ofHom σ) := y.2
  show (Spec.preimage (y.1 ≫ p)).hom = σ
  rw [h, Spec.preimage_map]
  rfl
