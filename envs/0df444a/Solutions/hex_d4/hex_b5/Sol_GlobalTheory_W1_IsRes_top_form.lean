-- Prove2me | solution 1 for GlobalTheory.W1.IsRes.top_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:46:04.139482+00:00
-- url     : https://prove2.me/submissions/ca01e80f-2597-4c0a-a181-b818d69769ad

import Mathlib
import Definitions.hex_c1.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGaloisCover
import Definitions.hex_84.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_FracZeroOfPos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.CechDR KaehlerDifferential
open GlobalTheory GlobalTheory.W1
variable {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M] {d : ℕ}
open GlobalTheory.W1.IsRes
variable {B : Type} [CommRing B] [Algebra ℂ B] {s : Fin d → B} {e : B →ₐ[ℂ] MvPowerSeries (Fin d) ℂ}
  {ρ : LC s (Om ℂ B d) →ₗ[ℂ] ℂ}
namespace GlobalTheory.W1.IsRes
theorem _root_.solution (hρ : IsRes s e ρ) (ω : Om ℂ B d) :
    ∃ h : B, ω = h • exteriorPower.ιMulti B d fun j => D ℂ B (s j) := hρ.2.1 ω
end GlobalTheory.W1.IsRes
