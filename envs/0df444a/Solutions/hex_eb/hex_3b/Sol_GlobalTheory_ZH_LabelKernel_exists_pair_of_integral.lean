-- Prove2me | solution 1 for GlobalTheory.ZH.LabelKernel.exists_pair_of_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:33:42.452484+00:00
-- url     : https://prove2.me/submissions/209e5920-32fb-4d7a-b9c8-a6783704880f

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_33.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueFactorOfIsAlgClosed
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Definitions.hex_93.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TwistedPrincipalPolarisationSectionsBaseChange
import Definitions.hex_5e.hex_01.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FurtherLawsOfLaws
import Definitions.hex_88.hex_20.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorsionPointsIntegral
import Definitions.hex_cc.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueTorusExtensionPointOfGroupPoint
import Definitions.hex_3e.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorsionPointQkStatement
import Definitions.hex_a3.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkUOfIntegralTorsionPoint
import Definitions.hex_54.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkUInvariantUnderFieldEmbeddingStatement
import Definitions.hex_79.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LabelMapKernelEqIntegralTorsion
import Theorems.hex_6a.hex_07.Thm_GlobalTheory_ZH_LabelKernel_ext_of_separated
import Theorems.hex_93.hex_3d.Thm_GlobalTheory_ZH_LabelKernel_toUnit_left
import Theorems.hex_0f.hex_23.Thm_GlobalTheory_ZH_LabelKernel_base_injective
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_4f.hex_46.Thm_GlobalTheory_CoordAdd_toUnit_left
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_5e.hex_a4.Thm_GlobalTheory_IntegralTorsionImage_push_eq
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_97.hex_8d.Thm_GlobalTheory_T_torsionPoint_qk_alt
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_de.hex_38.Thm_GlobalTheory_existsUnique_gtPt_of_point
import Theorems.hex_ac.hex_e0.Thm_GlobalTheory_qkToAkU_of_integral_torsion
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_58.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_of_iso
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_08.hex_61.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Rosenlicht_toUnit_left


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.LabelKernel
open GlobalTheory.TorsionIntegral
open GlobalTheory.FormalPoint GlobalTheory.TorusExt
variable {V : Type} [CommRing V] [IsDomain V] [IsLocalRing V] {I : Ideal V} {D : DegData V I}
  {A : PolAV (Sp (FractionRing V))} {G : Over (Sp V)} [GrpObj G] [IsCommMonObj G]
variable (hR : AdmBase V I) (hI : I ≠ ⊤) (U : Unif I D A G) {F : Type} [Field F] [Algebra (FractionRing V) F]
  {k : ℕ} (hk : 1 ≤ k)
include hR hI hk
namespace GlobalTheory.ZH.LabelKernel
theorem _root_.solution (hL : Laws) (X : 𝟙_ (Over (Sp V)) ⟶ G) (x : TFK (R := V) F ⟶ A.A) (hx : x ^ k = 1)
    (h : x.left ≫ U.gen.inv.left ≫ pullback.fst G.hom (jK V) = (toUnit (TF (R := V) F) ≫ X).left) :
    ∃ p : QkPt D.toPre F k, p.y = 0 ∧ QkToAkU U.toUnifPre F k p x := by
  have := U.gen_hom
  have := U.separated
  have : IsMonHom U.gen.symm.hom := inferInstanceAs (IsMonHom U.gen.inv)
  have gpb : IsGrpPullback A.A G (jK V) (U.gen.inv.left ≫ pullback.fst G.hom (jK V)) :=
    ((isGrpPullback_of_iso U.gen.symm).comp (isGrpPullback_pullback G (jK V))).congr (Category.id_comp _) rfl
  have e := IntegralTorsionImage.push_eq gpb X x (h.trans (Category.assoc _ _ _)) (𝟙 _)
  rw [Category.id_comp] at e
  have e₁ : toUnit (TF (R := V) F) ≫ X ^ k = toUnit (TF (R := V) F) ≫ 1 :=
    (map_pow (preHom _) X k).trans ((congrArg (· ^ k) e.symm).trans ((map_pow _ x k).symm.trans
      ((congrArg _ hx).trans ((map_one _).trans (MonObj.comp_one _).symm))))
  have hX : X ^ k = 1 := Over.OverMorphism.ext
    (ext_of_separated (B := G) base_injective (toUnit_left (V := V) (F := F)) _ _ (congrArg (fun q => q.left) e₁))
  obtain ⟨gp, hgp, -⟩ := existsUnique_gtPt_of_point V I hR hI D A G U.toUnifPre X
  obtain ⟨p, hp, hpg⟩ := (T.torsionPoint_qk_alt hL.globalFns V I hR hI D A G U.toUnifPre k X gp hX hgp).2 F
  exact ⟨p, hp, qkToAkU_of_integral_torsion hL V I hR hI D A G U k hk X gp hX hgp F p x hp hpg h⟩
end GlobalTheory.ZH.LabelKernel
