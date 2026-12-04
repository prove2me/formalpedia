-- Prove2me | solution 1 for GlobalTheory.Ex.CoordSeries.value_at_torsion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:28:56.72743+00:00
-- url     : https://prove2.me/submissions/21c93d93-df42-4607-af90-1e46aafb11a9

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_1f.hex_2e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullUUnitsCompatGeneric
import Definitions.hex_09.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionArithmetic
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_94.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExpansionBijectiveOverFields
import Definitions.hex_9c.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_MulPullOfCubeOfSymm
import Definitions.hex_38.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverOfSubsingleton
import Definitions.hex_1d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaPtEqUnitMulTh
import Definitions.hex_8e.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIntegralDegenerationValues
import Definitions.hex_96.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusTorsionPointsCorrespondValues
import Definitions.hex_1d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FamiliesValuesCorrespond
import Definitions.hex_cb.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationValuesIntOfAdmissibleBaseStatement
import Definitions.hex_53.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HasSumOfAdicSumUnitBallExtensionStatement
import Definitions.hex_e2.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SummableVtQTStatement
import Definitions.hex_6a.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HasSumGradedOfMulDegreeStatement
import Definitions.hex_d1.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ProductOfSectionsExpandsToConvolution
import Definitions.hex_68.hex_46.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsNsmulAndNeg
import Definitions.hex_8f.hex_81.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTorsionMapsCompatibleInLevelStatement
import Definitions.hex_b9.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpansionPullbackSectionEndomorphism
import Definitions.hex_36.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnivIdentity
import Definitions.hex_19.hex_85.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SymmetricLiftOddOrderActsAsExpansionOperator
import Definitions.hex_48.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueThetaConst
import Definitions.hex_b2.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsActValue
import Definitions.hex_76.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionCoordinatesEqDegenerationSeries
import Theorems.hex_42.hex_56.Thm_GlobalTheory_Ex_CoordSeries_exists_frm_pow
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_Ex_CoordSeries_exists_secA_mul
import Theorems.hex_95.hex_2e.Thm_GlobalTheory_Ex_CoordSeries_value_at_level
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_c5.hex_02.Thm_GlobalTheory_BoxExpansion_main
import Theorems.hex_9d.hex_cf.Thm_GlobalTheory_ConvOfProd_main
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_43.hex_66.Thm_GlobalTheory_Ex_AdicNormSum_main
import Theorems.hex_1b.hex_6c.Thm_GlobalTheory_Ex_IntVal_main
import Theorems.hex_52.hex_bf.Thm_GlobalTheory_ExtDiv_main
import Theorems.hex_05.hex_4f.Thm_GlobalTheory_FamDimension_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_c1.hex_32.Thm_GlobalTheory_IsGenerated_pow_add
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_fa.hex_a2.Thm_GlobalTheory_LiftTest_main
import Theorems.hex_de.hex_3a.Thm_GlobalTheory_PullInt_main
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_a9.hex_49.Thm_GlobalTheory_T_hasSum_of_adicSum_unitBallExtension
import Theorems.hex_19.hex_d1.Thm_GlobalTheory_T_uniformisation_torsion_maps_compatible_in_level
import Theorems.hex_31.hex_39.Thm_GlobalTheory_ThetaLin_main
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_ThickDiv_main
import Theorems.hex_1a.hex_89.Thm_GlobalTheory_UT_AdicValSum_main
import Theorems.hex_d9.hex_78.Thm_GlobalTheory_UT_CoefBasic_coef_basic
import Theorems.hex_d9.hex_a8.Thm_GlobalTheory_UT_CoefBasic_cst_eq
import Theorems.hex_43.hex_7f.Thm_GlobalTheory_UT_EvalLevel_value_at_level
import Theorems.hex_f0.hex_1b.Thm_GlobalTheory_UT_PhiMul_exists_frm_pow
import Theorems.hex_90.hex_62.Thm_GlobalTheory_UT_PhiMul_exists_secA_mul
import Theorems.hex_b8.hex_89.Thm_GlobalTheory_UT_PhiOrder_main
import Theorems.hex_1b.hex_db.Thm_GlobalTheory_UT_ProdConv_main
import Theorems.hex_1a.hex_e6.Thm_GlobalTheory_UT_PullDescent_main
import Theorems.hex_03.hex_71.Thm_GlobalTheory_UT_PullExp_main
import Theorems.hex_b4.hex_1a.Thm_GlobalTheory_UT_SymFrame_main
import Theorems.hex_65.hex_c4.Thm_GlobalTheory_UT_expBijF_and_expandsF_lin
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_fb.hex_17.Thm_P2M_GlobalTheory_T_hasSum_graded_of_mul_degree__c02842eb4fa7
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.CoordSeries
open ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.UT GlobalTheory.UT.CoefBasic GlobalTheory.UT.SymFrame GlobalTheory.Ex.GtValues
variable {R : Type} [CommRing R] [IsDomain R] [CharZero R] {I : Ideal R} {D : DegData R I} {A : PolAV (Sp (FractionRing R))}
  {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G] {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C]
  [CompleteSpace C] [IsAlgClosed C] [Algebra (FractionRing R) C]
attribute [local instance] TorusExt.gtGroup
namespace GlobalTheory.Ex.CoordSeries
theorem _root_.solution (hL : LL) (hB : AdmBase R I) (hG : IsSemiAbelian G) (U : Unif I D A G) (hC : CExt R I C)
    {w₀ ρ} (hN : NormW U.toUnifPre w₀ ρ) {n : ℕ} (hn : 1 ≤ n) (p : QkPt D.toPre C n) (x : TFK (R := R) C ⟶ A.A)
    (hx : QkToAkU U.toUnifPre C n p x) (e) (he : e.IsGen) {k : ℕ} (hk : 1 ≤ k) :
    ∃ (w : Frm D.toPre C k p.g.b) (u : C), w.IsGen ∧ u ≠ 0 ∧ ∀ (t : SecA A C k) s (c : C), U.ExpandsF C k w₀ t s →
      ValIs t x e c → Summable (coef s p.g w) → HasSum (coef s p.g w) (u * c) := by
  haveI : IsNoetherianRing R := hB.1
  have hbij := (expBijF_and_expandsF_lin hL R _ hB D A G hG U).1 C
  obtain ⟨ω, hω⟩ := (coef_basic R D.toPre C 1 p.g).1
  choose Ω hΩ hΩv using exists_frm_pow ω hω
  have pf : ∀ (k : ℤ) z J, val (powFrame A.A A.L x e k) (𝟙 _) z J = val e (𝟙 _) z J ^ k := fun k z J => map_zpow _ _ _
  obtain ⟨u, hu, H⟩ := GlobalTheory.T.hasSum_graded_of_mul_degree' C D.toPre.X (fun k a c => ∃ (t : SecA A C k) (s : Fam D.toPre C k),
      U.ExpandsF C k w₀ t s ∧ ValIs t x e c ∧ a = coef s p.g (Ω k)) n k hn hk
    (by
      rintro k k' _ _ c c' hk hk' ⟨t, s, hs, ht, rfl⟩ ⟨t', s', hs', ht', rfl⟩
      obtain ⟨t'', h''⟩ := exists_secA_mul t t'
      obtain ⟨s'', hs'', -⟩ := (hbij (k + k') (by omega) w₀ hN.1).1 t''
      refine ⟨_, ⟨t'', s'', hs'', fun z J hJ => ?_, rfl⟩, fun α => GlobalTheory.T.hasSum_of_adicSum_unitBallExtension R I C hC _ _ _
        (ProdConv.main hL R _ hB D A G hG U C w₀ hN.1 k k' _ hk hk' rfl t t' t'' s s' s'' hs hs' hs''
          (fun z J hJ => h'' _ _ z J hJ) p.g _ _ _ (hΩ k) (hΩ k') (hΩ _)
          (fun z J hJ => by rw [hΩv _ z J hJ, hΩv _ z J hJ, hΩv _ z J hJ, pow_add]) α)⟩
      have cm : @id ((TFK (R := R) C).left.presheaf.stalk z) (cst (R := R) C z (c * c')) =
          @id ((TFK (R := R) C).left.presheaf.stalk z) (cst (R := R) C z c) *
            @id ((TFK (R := R) C).left.presheaf.stalk z) (cst (R := R) C z c') :=
        (cst_eq (R := R) z _).trans ((map_mul _ _ _).trans
          (congrArg₂ (· * ·) (cst_eq (R := R) z _).symm (cst_eq (R := R) z _).symm))
      rw [h'' _ _ z J hJ, ht z J hJ, ht' z J hJ, pf, pf, pf, cm, Nat.cast_add, zpow_add, Units.val_mul]
      ring)
    (by
      let q : QkPt D.toPre C (n * k) := TorusExt.qkMk D.tau_bimult (k • p.y) p.g (by
        rw [mul_nsmul, TorusExt.qk_nsmul D.tau_bimult p, map_nsmul])
      have hq : QkToAkU U.toUnifPre C (n * k) q x :=
        ((GlobalTheory.T.uniformisation_torsion_maps_compatible_in_level hL R _ hB D A G hG U C n k _ hn hk rfl p q x).1 rfl rfl).1 hx
      obtain ⟨κ, hκ, Hκ⟩ := value_at_level hL hB hG U hC hN (Nat.mul_pos hn hk) q x hq e he (Ω _) (hΩ _)
      refine ⟨κ, hκ, ?_⟩
      rintro _ c ⟨t, s, hs, ht, rfl⟩
      exact Hκ t s c hs ht)
  exact ⟨Ω k, u, hΩ k, hu, fun t s c hs ht => H _ c ⟨t, s, hs, ht, rfl⟩⟩
end GlobalTheory.Ex.CoordSeries
