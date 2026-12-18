-- Prove2me | solution 1 for GlobalTheory.T.canonicalFamily_has_pointRigid_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T03:34:32.937562+00:00
-- url     : https://prove2.me/submissions/4b31c69b-5b22-4005-9650-8c7866d96d3a

import Mathlib
import Definitions.hex_59.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonicalFamilyHasPointRigidCoordinates
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_f7.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonicalFamilyHasPointRigidCoordinatesStatement
import Theorems.hex_8a.hex_60.Thm_GlobalTheory_UCanon_canon_hasRigidCoords


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H} (Xo : Moduli Dw l) (c : Coeff l) (φ : InvFun (𝓞 E)), ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], GlobalTheory.Mum.Base R → ∀ (C : MonoFam Xo c φ R) (Cn : Canon C), HasRigidCoords C := by
  first | exact @GlobalTheory.UCanon.canon_hasRigidCoords | exact GlobalTheory.UCanon.canon_hasRigidCoords | (intros; apply GlobalTheory.UCanon.canon_hasRigidCoords <;> assumption)
end _root_.GlobalTheory.T
