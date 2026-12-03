-- Prove2me | solution 1 for GlobalTheory.FormalExt.map_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T08:16:43.922154+00:00
-- url     : https://prove2.me/submissions/a1e812ce-bf7d-4336-b898-bb1ab9f2c19e

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9b.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AgreeOfCore
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_37.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLiftOfSchemeTheoreticallyDominant
import Definitions.hex_24.hex_99.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsIntegralAndIsNormalSchemeOfSmoothDvr
import Definitions.hex_cf.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenImmersionSpMapOfIsDiscreteValuationRing
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_8a.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCompletedPointOfThickenings
import Definitions.hex_81.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GenericIsoAgreesOnCompletePointsStatement
import Definitions.hex_f1.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EqClosedPointOfNotMemRange
import Definitions.hex_2f.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GenericIsoExtendsSemiAbelianDvrInducingFormal
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FormalExt
variable {R : Type} [CommRing R] (I : Ideal R)
namespace GlobalTheory.FormalExt
theorem _root_.solution (e : ℕ) {Y X : Over (Spec (CommRingCat.of R))} (ψ : Y ⟶ X)
    (j : thickObj R I e Y ⟶ thickObj R I e X) :
    (Over.pullback (thick R I e)).map ψ = j ↔ (fstG I e Y).left ≫ ψ.left = j.left ≫ (fstG I e X).left := by
  have e₁ : ((Over.pullback (thick R I e)).map ψ).left ≫ pullback.fst X.hom (thick R I e) =
      pullback.fst Y.hom (thick R I e) ≫ ψ.left := pullback.lift_fst _ _ _
  refine ⟨fun h => h ▸ e₁.symm, fun h => Over.OverMorphism.ext (pullback.hom_ext (e₁.trans h) ?_)⟩
  exact (Over.w _).trans (Over.w j).symm
end GlobalTheory.FormalExt
