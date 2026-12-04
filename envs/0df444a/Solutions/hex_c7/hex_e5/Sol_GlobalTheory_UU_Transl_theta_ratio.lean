-- Prove2me | solution 1 for GlobalTheory.UU.Transl.theta_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:02:19.678865+00:00
-- url     : https://prove2.me/submissions/4d526fb8-d046-47b3-9182-5c30eefb5002

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_99.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueSamePt
import Definitions.hex_19.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorusCoordAdd
import Definitions.hex_2e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniquePullB
import Definitions.hex_5b.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpFLinear
import Definitions.hex_17.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUnitLevels
import Definitions.hex_9d.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ThetaGrpActIterateEqOfPowEqOne
import Definitions.hex_7d.hex_36.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGenOfIso
import Definitions.hex_9d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsLevelPoint
import Definitions.hex_68.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SvalEqZeroOfWeightSum
import Definitions.hex_f1.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CombBijective
import Definitions.hex_5c.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FourierJacobiExpansionOverFieldInjective
import Definitions.hex_ec.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorsionTranslationActsOnExpansions
import Theorems.hex_f3.hex_6c.Thm_GlobalTheory_UU_Transl_left_inv_hom
import Theorems.hex_de.hex_53.Thm_GlobalTheory_UU_Transl_genHom_transl
import Theorems.hex_b4.hex_17.Thm_GlobalTheory_Cartier_SecMaps_isGen
import Theorems.hex_f5.hex_a3.Thm_GlobalTheory_FormalPoint_exists_ratio
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_41.hex_f4.Thm_GlobalTheory_UU_Transl_exists_gen_of_iso
import Theorems.hex_3d.hex_ce.Thm_GlobalTheory_UU_Transl_exists_unit_base
import Theorems.hex_e6.hex_97.Thm_GlobalTheory_UU_Transl_surj_fst
import Theorems.hex_6a.hex_ae.Thm_GlobalTheory_WeilCube_surj_fst
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_9a.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TWM_exists_ratio
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
noncomputable section
open GlobalTheory GlobalTheory.UU GlobalTheory.UU.Transl
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegPre R}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
  (U : PreU I D A G) {T : Over (Spec (CommRingCat.of R))} {F : Type} [Field F] [Algebra (FractionRing R) F]
open ReciprocityTheory.ChartRestriction.G.DVR
variable {U}
namespace GlobalTheory.UU.Transl
theorem _root_.solution (hG : GlobalFnsSt) {φ : TF (R := R) F ⟶ T} {x : T ⟶ G} {N : ℤ}
    (θ : ThetaGrp A.A A.L N (TFK (R := R) F)) (h : U.SamePt θ.pt (φ ≫ x))
    (t : LB.Gen (LB.LinComb U.P.L.L (K := Fin 2) ![(snd T G).left, ((fst T G ≫ x) * snd T G).left] ![N, -N]))
    (ht : t.IsGen) : ∃ c : Γ(Spec (CommRingCat.of F), ⊤)ˣ, ∀ (z : (TFK (R := R) F ⊗ A.A).left) (JA) (JG),
      Good A.L z JA → Good U.P.L.L z JG →
      wa U z JA JG (snd _ _) ^ N * val (L := A.L) θ.φ (𝟙 _) z JA =
        gm (fst (TFK (R := R) F) A.A).left z ⊤ c *
          val (Z := (TFK (R := R) F ⊗ A.A).left) t (lift (genτ A φ) (genHom U _ (snd (TFK (R := R) F) A.A))).left z JG *
          wa U z JA JG (translPt A.A θ.pt) ^ N := by
  obtain ⟨a, ha, va⟩ := exists_gen_of_iso U.P.L.isLB A.isLB U.wA U.wA_gen
    ![(snd (TFK (R := R) F) A.A ≫ U.gen.inv).left, (translPt A.A θ.pt ≫ U.gen.inv).left]
    (lift (genτ A φ) (genHom U _ (snd (TFK (R := R) F) A.A))).left
    (φ' := ![(snd (TFK (R := R) F) A.A).left, (translPt A.A θ.pt).left])
    (fun k => by
      fin_cases k
      exacts [left_inv_hom U _, left_inv_hom U _])
    (fun k => by
      fin_cases k
      · exact congrArg (fun q => q.left) (lift_snd (genτ A φ) (genHom U _ (snd (TFK (R := R) F) A.A))).symm
      · refine congrArg (fun q => q.left) ((genHom_transl h).trans ?_ : _ =
          lift (genτ A φ) (genHom U _ (snd (TFK (R := R) F) A.A)) ≫ ((fst T G ≫ x) * snd T G))
        rw [MonObj.comp_mul, lift_fst_assoc, lift_snd]) t ht
  obtain ⟨ρ, hρ⟩ := TorusCoord.exists_ratio A.isLB (fun _ _ _ => rfl) θ.φ θ.isGen a ha
  obtain ⟨c, hc⟩ := exists_unit_base (fst (TFK (R := R) F) A.A).left (lift (𝟙 _) (1 : TFK (R := R) F ⟶ A.A)).left
    (congrArg (fun q => q.left) (lift_fst (𝟙 _) (1 : TFK (R := R) F ⟶ A.A))) (surj_fst hG A.isAb _) ρ
  refine ⟨c, fun z JA JG hA hJG => ?_⟩
  have k := va _ (𝟙 _) z JG JA hJG hA
  have k₁ := hρ _ (𝟙 _) z JA hA
  rw [hc, Category.id_comp] at k₁
  simp only [Category.id_comp, Fin.prod_univ_two] at k
  have k' : val (Z := (TFK (R := R) F ⊗ A.A).left) t
      (lift (genτ A φ) (genHom U _ (snd (TFK (R := R) F) A.A))).left z JG =
      wa U z JA JG (snd _ _) ^ N * wa U z JA JG (translPt A.A θ.pt) ^ (-N) * val a (𝟙 _) z JA := k
  rw [k', k₁, zpow_neg]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel
end GlobalTheory.UU.Transl
