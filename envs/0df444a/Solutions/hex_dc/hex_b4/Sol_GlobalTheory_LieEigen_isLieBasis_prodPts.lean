-- Prove2me | solution 1 for GlobalTheory.LieEigen.isLieBasis_prodPts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:56:21.362601+00:00
-- url     : https://prove2.me/submissions/d7742dc2-ee26-4614-b90a-4b7476b41c45

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_5b.hex_a2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_FlagBasis
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_ac.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_Biextensions_CubicalExtendsSt
import Definitions.hex_4b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisBaseChange
import Definitions.hex_1a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ReductionSurjectiveOfIsNilpotent
import Definitions.hex_6b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPushEquiv
import Definitions.hex_a7.hex_22.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsIsComplEigenSubOfValuationRing
import Definitions.hex_8a.hex_36.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisEigen
import Theorems.hex_9d.hex_e1.Thm_GlobalTheory_LieEigen_isTangent_prodPts
import Theorems.hex_ea.hex_a9.Thm_GlobalTheory_LieEigen_exists_prodPts
import Theorems.hex_79.hex_9d.Thm_GlobalTheory_LieEigen_prodPts_injective
import Theorems.hex_48.hex_2a.Thm_GlobalTheory_LieEigen_prodPts_prodPts
import Theorems.hex_44.hex_66.Thm_GlobalTheory_SqZero_comp_lieExp
import Theorems.hex_32.hex_00.Thm_GlobalTheory_SqZero_lieExp_add
import Theorems.hex_3d.hex_b8.Thm_GlobalTheory_SqZero_lieExp_congr
import Theorems.hex_0b.hex_51.Thm_GlobalTheory_SqZero_prodPts_eq_lieExp
import Theorems.hex_36.hex_b7.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isLieComb_iff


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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.LieEigen
open ReciprocityTheory.ChartRestriction.G.Chart (prodPts scaleD dualMapR)
open GlobalTheory.SqZero (prodPts_eq_lieExp lieExp_add comp_lieExp lieExp_congr)
variable {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G] {n : ℕ}
  {v : Fin n → (epsR R ⟶ G)}
namespace GlobalTheory.LieEigen
theorem _root_.solution (hv : IsLieBasis v) {m : ℕ} (b : Module.Basis (Fin m) R (Fin n → R)) :
    IsLieBasis fun i => prodPts (b i) v := by
  refine ⟨fun i => isTangent_prodPts hv.1 _, fun w hw => ?_⟩
  obtain ⟨c, rfl⟩ := exists_prodPts hv hw
  refine ⟨b.equivFun c, (Chart.isLieComb_iff _ _ _).2 ?_, fun d hd => ?_⟩
  · rw [prodPts_prodPts hv.1, b.sum_equivFun]
  · replace hd := (Chart.isLieComb_iff _ _ _).1 hd
    rw [prodPts_prodPts hv.1] at hd
    rw [prodPts_injective hv hd, ← b.equivFun_symm_apply, LinearEquiv.apply_symm_apply]
end GlobalTheory.LieEigen
