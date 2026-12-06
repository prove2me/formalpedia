-- Prove2me | Theorems.hex_42.hex_6f.Thm_GlobalTheory_CompanionTheory_Ar_Fl_finrank_orthogonal_family
-- name    : GlobalTheory.CompanionTheory.Ar.Fl.finrank_orthogonal_family
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:06:08.997018+00:00
-- url     : https://prove2.me/theorems/426f8fb7-edee-5e55-a367-ce5760cc03ee
-- title:
--   Fl: finrank orthogonal family
-- statement:
--   The Fl construction uses the finrank orthogonal family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/ExistsOrthogonalLocalBasisExtension.lean#L50-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/ExistsOrthogonalLocalBasisExtension.lean#L50-L84

import Definitions.hex_4f.hex_f9.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_AlgebraMapIntegralCoeffsRaw
import Definitions.hex_11.hex_48.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_ExistsOrthogonalLocalBasisExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.CompanionTheory.Ar.Fl.finrank_orthogonal_family (D : Datum H) {p q : ℕ} (x' : Fin p → D.La) (ℓ : Nat.Primes) (hpq : p + q = D.p + D.q)
    (hdet : (gramE D x').det ≠ 0) (m : ℕ) (hm0 : m ≠ 0) (hm : ∀ y a, ∃ g : 𝓞 E, (g : E) = m * projectionCoeffs D x' y a) :
    Module.finrank (𝓞 E) (orthogonalFamilyAlt D x') = q := by sorry
