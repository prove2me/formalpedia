-- Prove2me | solution 1 for GlobalTheory.ThetaObjCompare.hasCoords_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T14:18:55.633144+00:00
-- url     : https://prove2.me/submissions/9d982f8c-9053-46ff-9d3a-6fe025510cca

import Mathlib
import Definitions.hex_7e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NotMemBasicOpenOfGeom
import Definitions.hex_e4.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_AwayLiftCompFromZeroRingHom
import Definitions.hex_a4.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIdealOfLocally
import Definitions.hex_94.hex_73.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsRingBaseChange
import Definitions.hex_a7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaConstantsUniqueUpToUnit
import Definitions.hex_75.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaCosetNonvanishingOfHasTh
import Definitions.hex_57.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaPointsVanishingIdealRadicalHomogeneous
import Definitions.hex_25.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CoordsExistsUnit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.ZM GlobalTheory.IndefiniteRowSideFullHecke.ThetaCosetLabels
noncomputable section
open GlobalTheory GlobalTheory.ThetaObjCompare
attribute [local instance] MvPolynomial.gradedAlgebra
open MvPolynomial HomogeneousIdeal
variable {σ B R R' : Type} [CommRing B] [CommRing R] [CommRing R'] {y : Sp R ⟶ PJ σ B} {β : B →+* R} {v w : σ → R}
namespace GlobalTheory.ThetaObjCompare
theorem _root_.solution : HasCoords y β v ↔ ∃ h, y = ProjPoint.ofHom (homogeneousSubmodule σ B) (eval₂Hom β v) h := by
  refine ⟨fun ⟨h, e⟩ => ⟨?_, e⟩, fun ⟨h, e⟩ => ⟨_, e⟩⟩
  have := ProjPoint.map_irrelevant_comp _ h (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom
  rwa [← RingHom.comp_assoc, ← CommRingCat.hom_comp, Iso.inv_hom_id, CommRingCat.hom_id, RingHom.id_comp] at this
end GlobalTheory.ThetaObjCompare
