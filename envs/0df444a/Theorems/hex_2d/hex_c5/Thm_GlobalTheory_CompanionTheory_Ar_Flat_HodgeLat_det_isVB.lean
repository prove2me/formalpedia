-- Prove2me | Theorems.hex_2d.hex_c5.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeLat_det_isVB
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.HodgeLat.det_isVB
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:47:20.872419+00:00
-- url     : https://prove2.me/theorems/2dc55396-5d0a-456b-a7b2-e3b81b7cbeef
-- title:
--   Hodge Lat: det is VB
-- statement:
--   The Hodge Lat construction uses the det is VB property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/LinearIndependentEigProj.lean#L275-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/LinearIndependentEigProj.lean#L275-L277

import Mathlib
import Definitions.hex_47.hex_6f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenericCentreSpecializes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_e8.hex_74.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LinearIndependentEigProj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField
open GlobalTheory.CompanionTheory.Ar.Flat.HodgeLat
open HodgeDeterminantLattice
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {E : Type} [Field E] [NumberField E] {V : Type} [AddCommGroup V] [Module Ω V]
  {L : Lat ξ V} {ρ : 𝓞 E →+* Module.End Ω V} {bar : 𝓞 E ≃+* 𝓞 E} {r : ℕ} (𝓗 : HodgeLat L ρ bar r) (σ : E →+* Ω)

theorem GlobalTheory.CompanionTheory.Ar.Flat.HodgeLat.det_isVB (hσ : ∀ (p : Cpt ξ) (a : 𝓞 E), σ (a : E) ∈ regAt ξ p) {u : Fin r → V × Module.Dual Ω V}
    (hu : LinearIndependent Ω u) (hsp : Submodule.span Ω (Set.range u) = HT.eigSp 𝓗.ρH σ) :
    (detLat (𝓗.quot σ) u).IsVB 1 ⊤ := by sorry
