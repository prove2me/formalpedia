-- Prove2me | solution 1 for GlobalTheory.UT.PsiPull.psi_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T07:59:25.960787+00:00
-- url     : https://prove2.me/submissions/06e61291-d909-49b4-a704-28712a867bdb

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_0c.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ValuationMultiplicationInvariance
import Definitions.hex_5e.hex_7e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PeriodicValuation
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_ad.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_GenMove
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_ae.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_AllDV
import Definitions.hex_de.hex_88.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueFamOfReps
import Definitions.hex_2e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFrameRatio
import Definitions.hex_e3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GtOntoDivisibleKernel
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_09.hex_88.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpBijFAndExpandsFLin
import Definitions.hex_a2.hex_25.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValueAtOrigin
import Definitions.hex_48.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueThetaConst
import Definitions.hex_bf.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DenseTorsionAndEqOne
import Definitions.hex_71.hex_22.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsIsGenOfInvariant
import Definitions.hex_dc.hex_31.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformizationEndomorphismCalculusStatement
import Definitions.hex_e3.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RosatiAdjointAbelianPartAndClassifyingMapLinearStatement
import Definitions.hex_5f.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpansionPullbackSectionEndomorphismStatement
import Definitions.hex_a3.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PsiCompEndomorphismEqPowOfPullbackIso
import Theorems.hex_ca.hex_05.Thm_GlobalTheory_UT_PsiPull_val_twist_zero
import Theorems.hex_de.hex_f5.Thm_GlobalTheory_UT_PsiPull_kappa_add
import Theorems.hex_9f.hex_21.Thm_GlobalTheory_UT_PsiPull_fe_zero
import Theorems.hex_0c.hex_9d.Thm_GlobalTheory_UT_PsiPull_exists_comp_eq
import Theorems.hex_58.hex_c7.Thm_GlobalTheory_UT_PsiPull_exists_torsion_ne_zero
import Theorems.hex_8c.hex_70.Thm_GlobalTheory_UT_PsiPull_exists_pull_val
import Theorems.hex_36.hex_4a.Thm_GlobalTheory_UT_PsiPull_alg_units
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_5e.hex_99.Thm_GlobalTheory_EndCalc_Rep_cub
import Theorems.hex_ea.hex_c9.Thm_GlobalTheory_FamFree_exists_fam_support
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_a3.hex_52.Thm_GlobalTheory_T_rosatiAdjoint_abelianPart_and_classifying_map_linear
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_cd.hex_11.Thm_GlobalTheory_TorusNil_exists_pt
import Theorems.hex_39.hex_6e.Thm_GlobalTheory_UT_CoefBasic_exists_pt
import Theorems.hex_d3.hex_fe.Thm_GlobalTheory_UT_EvalZero_val_comp_map
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_dc.hex_75.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_apply
import Theorems.hex_e2.hex_74.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_symm_zeroOver
import Theorems.hex_4f.hex_1f.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_some
import Theorems.hex_cf.hex_a0.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_toAffineLift
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_zero
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_75.hex_29.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_apply
import Theorems.hex_cc.hex_23.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_symm_zeroOver
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_2f.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_pt
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_13.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_good
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_some
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_toAffineLift
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_zero
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.UT GlobalTheory.UT.PsiPull
open GlobalTheory.UT.CoefBasic
namespace GlobalTheory.UT.PsiPull
theorem _root_.solution : LL → TwistBCSpanStatement → TWM.VRatioGtStatement → TWStatement → UUStatement → AllUF fun {R} _ _ {I} {D} {A} {G} _ _ U F _ _ => ∀ E E' : EndU U.toUnifPre, LBIso (cubeLB G ![fst G G ≫ E.aG, snd G G] U.LG.L) (cubeLB G ![fst G G, snd G G ≫ E'.aG] U.LG.L) → Function.Injective E.h → ∀ ν : ℕ, 1 ≤ ν → (∀ y, E.h (E'.h y) = ν • y) → (∃ β : LB.Gen (LB.LinComb U.LG.L (K := Fin 2) ![𝟙 _, E.aG.left] ![(ν : ℤ), -((1 : ℕ) : ℤ)]), β.IsGen) → ∀ κ : LB.Gen (kapLB D.toPre E.aB ν 1), Normd κ → ∀ y (z : (TK R).left) J, Good D.toPre.P.L z J → val (D.toPre.psi (E'.h y)) (𝟙 _) z J * rigV D.toPre (TK R).hom z J = val (D.toPre.psi y) (𝟙 _) z J ^ ν * val κ (D.toPre.xK y) z J * rigV D.toPre (TK R).hom z J ^ ν := by
  intro hL _ _ _ _ R _ _ _ I hI D A G _ _ hG U F _ _ _ E E' hR hE ν hν hh hβ κ hκ y z J hJ
  have hGF := hL.1.globalFns
  have := hI.1
  have := E.homB
  have : CharZero (FractionRing R) := charZero_of_injective_algebraMap (IsFractionRing.injective R _)
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap (FractionRing R) F).injective
  have hc := (T.rosatiAdjoint_abelianPart_and_classifying_map_linear hL R I hI D A G hG U E E' hR).2.2.2 y
  have hc' : cP D.toPre (TF (R := R) F) (E'.h y) = cP D.toPre _ y ≫ E.aB := by rw [cP, hc, ← Category.assoc]; rfl
  obtain ⟨s, hs⟩ := FamFree.exists_fam_support (D := D.toPre) (F := F) hGF hL.2.1.secTwist D.tau_bimult le_rfl 0
  obtain ⟨x, j, hx, hu⟩ := exists_torsion_ne_zero hL.1 (s.s 0) ((hs 0).2 ⟨0, by simp⟩) (l := ν + 1) (by omega)
  obtain ⟨b₁, rfl⟩ := exists_comp_eq hL.1 E.aB hν κ hκ.1 (Nat.one_le_pow _ _ (by omega))
    (Nat.Coprime.pow_left j (by simp)) x hx
  obtain ⟨b, rfl⟩ : ∃ b, b * cP D.toPre (TF (R := R) F) y = b₁ := ⟨_, inv_mul_cancel_right _ _⟩
  obtain ⟨s', hs'⟩ := exists_pull_val hL R I hI D A G hG U F E hE ν hν hβ κ hκ s
  have key : ∀ (z : (TF (R := R) F).left) J, Good D.toPre.P.L z J →
      @id ((TF (R := R) F).left.presheaf.stalk z)ˣ (val (D.toPre.psi (E'.h y)) (jFK (R := R) F) z J) *
        rigV D.toPre (TF (R := R) F).hom z J =
      @id ((TF (R := R) F).left.presheaf.stalk z)ˣ (val (D.toPre.psi y) (jFK (R := R) F) z J) ^ ν *
        val κ (cP D.toPre (TF (R := R) F) y).left z J * rigV D.toPre (TF (R := R) F).hom z J ^ ν := by
    intro z J hJ
    have C : IsCub (th D.toPre (T := TF (R := R) F) z J) := isCub_cubV D.toPre.cub hJ
    have h₂ := hs' 0 (b * cP D.toPre _ y) z J hJ
    have h₄ := fe_zero hGF D.tau_bimult s (E'.h y) (one_nsmul _).symm (b ≫ E.aB) z J hJ
    rw [hc', ← MonObj.mul_comp] at h₄
    have e : ∀ χ, χ = 0 → ∀ r : (TF (R := R) F).left ⟶ _, sval (s'.s χ) r z J = sval (s'.s 0) r z J := by
      rintro _ rfl _; rfl
    rw [e _ (map_zero E.h)] at h₂
    exact alg_units (hu z J hJ) (hs' (E'.h y) b z J hJ) h₂ (fe_zero hGF D.tau_bimult s' y (hh y) b z J hJ) h₄
      (val_twist_zero hGF E.aB (map_zero E.h) (E.u 0) (E.u_norm 0) _ z J hJ)
      (by rw [cubN, Finset.prod_range_one, pow_zero, _root_.mul_one, C.face])
      (kappa_add hGF E.aB (hh y) hc κ hκ (E.u (E'.h y)) (E.u_norm _) b z J hJ)
  obtain ⟨z'⟩ := exists_pt (R := R) (F := F)
  obtain rfl : z = jFK (R := R) F z' := Subsingleton.elim (α := PrimeSpectrum (FractionRing R)) _ _
  let ρ := jFK (R := R) F
  have : Surjective ρ := ⟨fun x => ⟨z', Subsingleton.elim (α := PrimeSpectrum (FractionRing R)) _ _⟩⟩
  have : Flat ρ := inferInstanceAs (Flat (Spec.map (CommRingCat.ofHom (algebraMap (FractionRing R) F))))
  have : Epi ρ := Flat.epi_of_flat_of_surjective ρ
  obtain ⟨J', hJ', e⟩ := exists_good D.toPre.P.L D.toPre.P.isLB (Z := Spec (CommRingCat.of F)) z'
    (fun ψ : (TK R).left ⟶ D.toPre.P.A.left => ρ ≫ ψ) J
    (fun a b e => congrArg J ((cancel_epi ρ).1 e)) (fun ψ => hJ ψ)
  obtain rfl : (fun ψ => J' (ρ ≫ ψ)) = J := funext e
  have hinj : Function.Injective (ρ.stalkMap z').hom := by
    let _ := (ρ.stalkMap z').hom.toAlgebra
    have : Module.Flat ((TK R).left.presheaf.stalk (ρ z')) ((Spec (CommRingCat.of F)).presheaf.stalk z') :=
      Flat.stalkMap ρ z'
    have : IsLocalHom (algebraMap ((TK R).left.presheaf.stalk (ρ z')) ((Spec (CommRingCat.of F)).presheaf.stalk z')) :=
      inferInstanceAs (IsLocalHom (ρ.stalkMap z').hom)
    have : Module.FaithfullyFlat ((TK R).left.presheaf.stalk (ρ z')) ((Spec (CommRingCat.of F)).presheaf.stalk z') :=
      Module.FaithfullyFlat.of_flat_of_isLocalHom
    exact FaithfulSMul.algebraMap_injective ((TK R).left.presheaf.stalk (ρ z')) _
  have v₁ := fun χ => EvalZero.val_comp_map (D.toPre.psi χ) ρ (𝟙 _) ρ (Category.comp_id _) z' hJ'
  have v₂ := EvalZero.val_comp_map (L := D.toPre.P.L) (φ := fun _ : PUnit => eSec D.toPre.P.A) (ε := fun _ => 1)
    D.toPre.rig ρ (TK R).hom (TF (R := R) F).hom rfl z' hJ'
  have v₃ := EvalZero.val_comp_map κ ρ (D.toPre.xK y) (cP D.toPre (TF (R := R) F) y).left
    (Category.assoc _ _ _).symm z' hJ'
  refine Units.ext (hinj ?_)
  rw [Units.val_mul, Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, map_mul, map_mul,
    map_mul, map_pow, map_pow]
  have k := congrArg Units.val (key z' J' hJ')
  rw [Units.val_mul, Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val] at k
  exact (congrArg₂ (· * ·) (v₁ _) v₂).symm.trans (k.trans
    (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg (· ^ ν) (v₁ y)) v₃) (congrArg (· ^ ν) v₂)))
end GlobalTheory.UT.PsiPull
