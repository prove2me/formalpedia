-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.KillsAdic.charVal_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:19:08.005377+00:00
-- url     : https://prove2.me/submissions/104f9388-c2c6-462d-afcd-7865688f451d

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_8d.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLie
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_f8.hex_37.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EqZeroOfMemMapPow
import Definitions.hex_b5.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CharValMultiplicativeStatement
import Definitions.hex_c7.hex_d9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SpecialMapFinite
import Definitions.hex_73.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_KillsOverOfAdicCompletion
import Theorems.hex_c7.hex_9e.Thm_GlobalTheory_T_charVal_multiplicative


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.KillsAdic
variable {S : Scheme.{0}} {X : Type} [AddCommGroup X]
namespace GlobalTheory.CompanionTheory.Ar.KillsAdic
theorem _root_.solution {A A' : Type} [CommRing A] [CommRing A'] {a : Sp A ⟶ S} {a' : Sp A' ⟶ S} (h : A →+* A')
    (e : spMap h ≫ a = a') (t : Over.mk a ⟶ splitTorus S X) (χ : X) :
    charVal ((Over.homMk (spMap h) e : Over.mk a' ⟶ Over.mk a) ≫ t) χ = h (charVal t χ) := by
  subst e
  exact (GlobalTheory.T.charVal_multiplicative S X A a).2.2.2.2.2 A' h t _ (by simp) χ
end GlobalTheory.CompanionTheory.Ar.KillsAdic
