-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.CptIn.Intr.valAt_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:52:49.199108+00:00
-- url     : https://prove2.me/submissions/e7baf1d5-2b84-464a-80c4-2fb5cccd6e21

import Mathlib
import Definitions.hex_3b.hex_96.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsPullWedge
import Definitions.hex_c9.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemOfAevalEqZero
import Definitions.hex_b8.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIsLocalRingIsFractionRingStalk
import Definitions.hex_0a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProdUpdateDiv
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_fc.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFormNotInCoordIdeal
import Theorems.hex_fd.hex_98.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CptIn_Intr_genMap_germ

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.CptIn GlobalTheory.CompanionTheory.Ar.Flat.CptIn.Intr
open GlobalTheory.CompanionTheory.Ar.Flat.UnitChart
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
namespace GlobalTheory.CompanionTheory.Ar.Flat.CptIn.Intr
theorem _root_.solution {ξ : Spec (CommRingCat.of Ω) ⟶ X} {U : X.Opens} (hη : genPt ξ ∈ U)
    (sp : ∀ q : X, q ∈ U → genPt ξ ⤳ q) (z : Spec (CommRingCat.of ℂ) ⟶ X)
    (hz : z (IsLocalRing.closedPoint (CommRingCat.of ℂ)) ∈ U) (su sv : Γ(X, U))
    (hv : (Scheme.stalkClosedPointTo z).hom (X.presheaf.germ U _ hz sv) ≠ 0) :
    ValAt ξ z (ev ξ U hη su / ev ξ U hη sv)
      ((Scheme.stalkClosedPointTo z).hom (X.presheaf.germ U _ hz su) /
        (Scheme.stalkClosedPointTo z).hom (X.presheaf.germ U _ hz sv)) := by
  have hunit : IsUnit (X.presheaf.germ U _ hz sv) :=
    isUnit_of_map_unit (Scheme.stalkClosedPointTo z).hom _ (IsUnit.mk0 _ hv)
  obtain ⟨t, ht⟩ := hunit.exists_right_inv
  let q : Cpt ξ := ⟨z (IsLocalRing.closedPoint (CommRingCat.of ℂ)), sp _ hz⟩
  have h1 : ev ξ U hη sv * genMap ξ q t = 1 := by
    rw [← genMap_germ hη q hz, ← map_mul, ht, map_one]
  have h2 : (Scheme.stalkClosedPointTo z).hom (X.presheaf.germ U _ hz sv) *
      (Scheme.stalkClosedPointTo z).hom t = 1 := by
    rw [← map_mul, ht, map_one]
  refine ⟨sp _ hz, X.presheaf.germ U _ hz su * t, ?_, ?_⟩
  · change genMap ξ q _ = _
    rw [map_mul, genMap_germ hη q hz, div_eq_mul_inv, inv_eq_of_mul_eq_one_right h1]
  · rw [map_mul, div_eq_mul_inv, inv_eq_of_mul_eq_one_right h2]
end GlobalTheory.CompanionTheory.Ar.Flat.CptIn.Intr
