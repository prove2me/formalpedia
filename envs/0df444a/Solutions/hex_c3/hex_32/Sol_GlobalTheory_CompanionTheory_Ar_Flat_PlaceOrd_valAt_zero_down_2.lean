-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.Flat.PlaceOrd.valAt_zero_down
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T18:46:04.799902+00:00
-- url     : https://prove2.me/submissions/a431d726-468d-4653-bdec-f9ecfe1ccc41

import Mathlib
import Definitions.hex_3b.hex_96.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsPullWedge
import Definitions.hex_e8.hex_83.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsConnectedZeroSetOfIsProperStatement
import Definitions.hex_58.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineDegreeSpecialFibreStatement
import Definitions.hex_12.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkClosedPointToGermTop
import Definitions.hex_18.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperDvrModelLatticeValuation
import Theorems.hex_a1.hex_66.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Flat_PlaceOrd_genMap_stalkMap__48598f810909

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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.PlaceOrd
variable {X X' : Scheme.{0}} {Ω : Type} [Field Ω]
variable {ξ' : Spec (CommRingCat.of Ω) ⟶ X'} {g : X' ⟶ X}
namespace GlobalTheory.CompanionTheory.Ar.Flat.PlaceOrd
theorem _root_.solution {R : Type} [CommRing R] [IsLocalRing R] (hc : IsCptGen ξ')
    (z : Spec (CommRingCat.of R) ⟶ X') {ϖ u l : Ω} (e : l = ϖ * u) (h : genPt ξ' ⤳ centre z)
    (hv : ValAt ξ' z ϖ 0) (hu : u ∈ regAt ξ' ⟨centre z, h⟩)
    (hl : l ∈ regAt (ξ' ≫ g) (push ξ' g ⟨centre z, h⟩)) : ValAt (ξ' ≫ g) (z ≫ g) l 0 := by
  obtain ⟨h', s, hs, h0⟩ := hv
  obtain ⟨t, ht⟩ : ∃ t : X'.presheaf.stalk (centre z), genMap ξ' ⟨centre z, h⟩ t = u := hu
  obtain ⟨w, hw⟩ := hl
  have e1 : (g.stalkMap (centre z)).hom w = s * t := by
    apply hc.inj ⟨centre z, h⟩
    rw [genMap_stalkMap₀ ξ' g ⟨centre z, h⟩ (push ξ' g ⟨centre z, h⟩).2 w, map_mul, ht]
    refine hw.trans ?_
    rw [e, ← hs]
  have e2 : (Scheme.stalkClosedPointTo (z ≫ g)).hom w =
      (Scheme.stalkClosedPointTo z).hom ((g.stalkMap (centre z)).hom w) :=
    congrArg (fun t => t.hom w) (Scheme.stalkClosedPointTo_comp z g)
  refine ⟨(push ξ' g ⟨centre z, h⟩).2, w, hw, e2.trans ?_⟩
  rw [e1]
  exact (map_mul (Scheme.stalkClosedPointTo z).hom s t).trans
    ((congrArg (fun x : R => x * (Scheme.stalkClosedPointTo z).hom t) h0).trans (zero_mul _))
end GlobalTheory.CompanionTheory.Ar.Flat.PlaceOrd
