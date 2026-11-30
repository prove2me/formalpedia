-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.bt_exists_bc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:51:44.130677+00:00
-- url     : https://prove2.me/submissions/94affdee-4791-49d7-becd-33c400fa1132

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_28.hex_0a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_Models
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_85.hex_9f.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_BtExistsBc
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar.BT GroundTheory.PAdicHodge
open PositivityTheory PositivityTheory.UnitarySelfGeneration
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
variable {R : Type} [CommRing R] [IsDomain R] {T : Type} [CommGroup T]
variable {R' : Type} [CommRing R'] [IsDomain R']
namespace PositivityTheory.UnitarySelfGeneration
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] (T : Type) [CommGroup T] [Finite T] (Γ : QFGroup R T) (R' : Type) [CommRing R'] [IsDomain R'] (φ : R →+* R'), Function.Injective φ → ∃ (Γ' : QFGroup R' T) (F : Γ'.G.left ⟶ Γ.G.left), Γ'.IsBaseChange Γ φ F := by
  intro R _ _ T _ _ Γ R' _ _ φ hφ
  have h := isGrpPullback_pullback Γ.G (spMap φ)
  refine ⟨bcGroup Γ hφ, pullback.fst Γ.G.hom (spMap φ), h.1, h.2, FractionRing R, inferInstance, algebraMap R _,
    RingHom.id _, fracMap hφ, fun t => (Γ.pt t).left, Function.injective_id, rfl, fracMap_comp hφ,
    fun t => Over.w (Γ.pt t), fun t => ?_, fun t => (bcPt_fst Γ hφ t).symm⟩
  rw [CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]
end PositivityTheory.UnitarySelfGeneration
