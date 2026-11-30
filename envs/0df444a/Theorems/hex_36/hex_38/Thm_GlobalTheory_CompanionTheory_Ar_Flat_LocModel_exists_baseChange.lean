-- Prove2me | Theorems.hex_36.hex_38.Thm_GlobalTheory_CompanionTheory_Ar_Flat_LocModel_exists_baseChange
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.LocModel.exists_baseChange
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:33:12.400658+00:00
-- url     : https://prove2.me/theorems/363868aa-f4c8-5256-9482-90bb988980fa
-- title:
--   Loc Model: exists base Change
-- statement:
--   The Loc Model construction uses the exists base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DvrModelOfNumberFieldPlace.lean#L113-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DvrModelOfNumberFieldPlace.lean#L113-L159

import Mathlib
import Definitions.hex_3b.hex_96.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsPullWedge
import Definitions.hex_f4.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteTypeOverIntegersModel
import Definitions.hex_fb.hex_93.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuativeLiftExistsUnique
import Definitions.hex_fc.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueSection
import Definitions.hex_7a.hex_75.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperPullbackLineBundle
import Definitions.hex_cc.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DvrModelOfNumberFieldPlace
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.LocModel
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}

theorem GlobalTheory.CompanionTheory.Ar.Flat.LocModel.exists_baseChange {R O : Type} [CommRing R] [CommRing O] [Algebra R O] (M : Submonoid R) [IsLocalization M O]
    [Algebra O Ω] (hall : ∀ q : X, genPt ξ ⤳ q) (hG : IsCptGen ξ) (t : X ⟶ Spec (CommRingCat.of R)) [IsProper t]
    (ht : ξ ≫ t = Spec.map (CommRingCat.ofHom ((algebraMap O Ω).comp (algebraMap R O))))
    (hst : ∀ (p : Cpt ξ) (ρ : R →+* X.presheaf.stalk p.1),
      (∀ a, genMap ξ p (ρ a) = algebraMap O Ω (algebraMap R O a)) →
        X.fromSpecStalk p.1 ≫ t = Spec.map (CommRingCat.ofHom ρ : CommRingCat.of R ⟶ X.presheaf.stalk p.1)) :
    ∃ (X' : Scheme.{0}) (ξ' : Spec (CommRingCat.of Ω) ⟶ X') (s : X' ⟶ Spec (CommRingCat.of O)) (g : X' ⟶ X),
      IsProper s ∧ ξ' ≫ s = Spec.map (CommRingCat.ofHom (algebraMap O Ω)) ∧ ξ' ≫ g = ξ ∧ IsCptGen ξ' ∧
        (∀ q' : X', genPt ξ' ⤳ q') ∧
        (∀ (p' : Cpt ξ') (p : Cpt ξ), p.1 = g p'.1 → ∀ a : Ω, a ∈ regAt ξ' p' ↔ a ∈ regAt ξ p) ∧
        ∀ p : Cpt ξ, (∀ b : O, algebraMap O Ω b ∈ regAt ξ p) → ∃ p' : Cpt ξ', g p'.1 = p.1 := by sorry
