-- Prove2me | Theorems.hex_1d.hex_ae.Thm_GlobalTheory_UPel_HT_ES_IsogRep_exists_rep
-- name    : GlobalTheory.UPel.HT.ES.IsogRep.exists_rep
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T04:10:40.981349+00:00
-- url     : https://prove2.me/theorems/1dae354d-3b72-5f04-8956-6896f40ba568
-- title:
--   Isog Rep: exists rep
-- statement:
--   The Isog Rep construction uses the exists rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorTypeTjIsogeniesRepresentable.lean#L108-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorTypeTjIsogeniesRepresentable.lean#L108-L178

import Mathlib
import Definitions.hex_1e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuasiInv
import Definitions.hex_77.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RangeSubsetOfGeom
import Definitions.hex_39.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHarrisTaylorObjectPullbackTer
import Definitions.hex_04.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorPullbackAbelianMapUniqueOfBaseEqStatement
import Definitions.hex_ce.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorPullbackCompFactorsStatement
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_e1.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiInverseIsogenyPairBaseChangeGrpPullbackStatement
import Definitions.hex_6a.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiInverseIsogenySquareCompatCompQuasiInvStatement
import Definitions.hex_1d.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelStableIffPulledBackIdentityStatement
import Definitions.hex_83.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorTypeIffPulledBackIdentityStatement
import Definitions.hex_0e.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolKerAtPullbackOfIsGrpPullback
import Definitions.hex_42.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrderActionDescentAlongIsogenyStatement
import Definitions.hex_b5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorLieOfQuasiInverseIsogenyStatement
import Definitions.hex_a3.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolarizationDescentOfQuasiIsogeny
import Definitions.hex_55.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiInverseRootBundleSymmetricStatement
import Definitions.hex_04.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiInverseRootBundleRosatiDescendedActionStatement
import Definitions.hex_5d.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelAmpleDiagRootPullbackQuasiInverseStatement
import Definitions.hex_a1.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationDescentAlongQuasiIsogenyCompat
import Definitions.hex_8f.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowPolarizationIsoPullbackOfDescent
import Definitions.hex_2d.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationKernelOfPIsogenyQuasiInverse
import Definitions.hex_6f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsObjMapOfPIsogenyPullback
import Definitions.hex_e4.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsogenyRepresentableFiniteEtaleStatement
import Definitions.hex_5b.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClopenKernelStableHarrisTaylorStatement
import Definitions.hex_26.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorPullbackKernelLocusIsClopenStatement
import Definitions.hex_50.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClopenLocusOfAnnihilator
import Definitions.hex_a3.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorTypeTjIsogeniesRepresentable
import Theorems.hex_cb.hex_c1.Thm_Formalism_HC_D7_exists_rep
import Theorems.hex_af.hex_96.Thm_GlobalTheory_CompanionTheory_Ultra_exists_rep
import Theorems.hex_91.hex_1f.Thm_GlobalTheory_GroupGlue_exists_rep
import Theorems.hex_b9.hex_44.Thm_GlobalTheory_LevelCover_exists_rep
import Theorems.hex_6f.hex_60.Thm_GlobalTheory_MatchParts_exists_rep
import Theorems.hex_ab.hex_e2.Thm_GlobalTheory_PerfectPairing_exists_rep
import Theorems.hex_7d.hex_85.Thm_GlobalTheory_PointUnif_IsExp_exists_rep
import Theorems.hex_74.hex_33.Thm_GlobalTheory_Reg_SecGlue_exists_rep
import Theorems.hex_d1.hex_c5.Thm_GlobalTheory_SimLift_exists_rep
import Theorems.hex_5a.hex_01.Thm_GlobalTheory_ThetaRational_exists_rep
import Theorems.hex_f7.hex_e8.Thm_GlobalTheory_UU_Weight_exists_rep
import Theorems.hex_0c.hex_50.Thm_GlobalTheory_WeightPoint_exists_rep
import Theorems.hex_06.hex_65.Thm_GlobalTheory_ZH_WeightZeroUnit_exists_rep
import Theorems.hex_f1.hex_e1.Thm_GlobalTheory_ZJ_KerSubgroup_exists_rep
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_20.hex_77.Thm_P2M_UpperTheory_Reformulated_B_FiniteTypeDescent_main__3dbb7f300c14
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.ES
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.ES GlobalTheory.UPel.HT.ES.IsogRep

theorem GlobalTheory.UPel.HT.ES.IsogRep.exists_rep : ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (R : Type) [CommRing R] [IsNoetherianRing R] (b : Base D R) (N : ℕ), 3 ≤ N → N.Coprime p → IsUnit ((p : ℕ) : R) → ∀ (r : ℤ) (w : Ideal (𝓞 D.F)) (j c : ℕ), w.IsMaximal → uIdeal D r ≤ w → j ≤ D.n → (∃ e : ℕ, c = p ^ e ∧ (0 < j → 0 < e)) → D.m = 1 → ∀ (S : Scheme.{0}) [IsLocallyNoetherian S] (s : S ⟶ Sp R) (o : Obj b N s), ∃ (Y : Over S) (o₀ : Obj b N (Y.hom ≫ s)) (m₀ : ObjMap o₀ o Y.hom) (o' : Obj b N (Y.hom ≫ s)) (ψ : o₀.A ⟶ o'.A), IsFinite Y.hom ∧ Etale Y.hom ∧ IsPIsog c o₀ o' ψ ∧ IsTj r w j o₀ o' ψ ∧ ∀ (T : Scheme.{0}) (x : T ⟶ S) (o₁ o₁' : Obj b N (x ≫ s)) (m : ObjMap o₁ o x) (ψ₁ : o₁.A ⟶ o₁'.A), IsPIsog c o₁ o₁' ψ₁ → IsTj r w j o₁ o₁' ψ₁ → ∃! y : T ⟶ Y.left, y ≫ Y.hom = x ∧ ∃ (m₀' : ObjMap o₁ o₀ y) (m₁ : ObjMap o₁' o' y), m₀'.φ ≫ ψ.left = ψ₁.left ≫ m₁.φ := by sorry
