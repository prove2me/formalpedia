-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.Flat.PlaceOrd.pull_span_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T19:45:48.494961+00:00
-- url     : https://prove2.me/submissions/06cee0fa-107d-4fd9-aa2e-4c35136122a5

import Mathlib
import Definitions.hex_3b.hex_96.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsPullWedge
import Definitions.hex_e8.hex_83.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsConnectedZeroSetOfIsProperStatement
import Definitions.hex_58.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineDegreeSpecialFibreStatement
import Definitions.hex_12.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkClosedPointToGermTop
import Definitions.hex_18.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperDvrModelLatticeValuation
import Theorems.hex_d2.hex_92.Thm_GlobalTheory_CompanionTheory_Ar_Flat_PlaceOrd_tr_eq_span_iff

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
variable (hr : ∀ p, regAt ξ' p = regAt (ξ' ≫ g) (push ξ' g p)) {L : Lat (ξ' ≫ g) Ω}
include hr
namespace GlobalTheory.CompanionTheory.Ar.Flat.PlaceOrd
theorem _root_.solution (p : Cpt ξ') (S : Set Ω) :
    pullL hr L p = Submodule.span (regAt ξ' p) S ↔
      L (push ξ' g p) = Submodule.span (regAt (ξ' ≫ g) (push ξ' g p)) S :=
  tr_eq_span_iff _ _ _
end GlobalTheory.CompanionTheory.Ar.Flat.PlaceOrd
