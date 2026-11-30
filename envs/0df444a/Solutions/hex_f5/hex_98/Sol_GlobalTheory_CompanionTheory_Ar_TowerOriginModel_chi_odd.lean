-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.TowerOriginModel.chi_odd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:44:02.316502+00:00
-- url     : https://prove2.me/submissions/6f95fdbb-7155-42ff-9d51-1e45690ccf4a

import Mathlib
import Definitions.hex_db.hex_23.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TowerOrigin
import Definitions.hex_21.hex_f6.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BadExists

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TowerOriginModel
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Tor.Level H}
  {Xo : Moduli D l} {c : Coeff l}
namespace GlobalTheory.CompanionTheory.Ar.TowerOriginModel
theorem _root_.solution (H : Host E) :
    haveI : Fact H.d.Prime := ⟨H.d_prime⟩
    ((quadraticChar (ZMod H.d)).ringHomComp (Int.castRingHom ℂ)) (-1) = -1 := by
  haveI : Fact H.d.Prime := ⟨H.d_prime⟩
  have h4 : H.d % 4 = 3 := by have := H.d_mod; omega
  have h2 : ringChar (ZMod H.d) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]; have := H.d_mod; omega
  rw [MulChar.ringHomComp_apply, quadraticChar_neg_one h2, ZMod.card, ZMod.χ₄_nat_three_mod_four h4]
  simp
end GlobalTheory.CompanionTheory.Ar.TowerOriginModel
