-- Prove2me | solution 2 for GlobalTheory.BdDim.UnivExt.exists_pow
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T09:42:31.607845+00:00
-- url     : https://prove2.me/submissions/3e213b1c-3bea-4b03-9147-624debaa5298

import Mathlib
import Definitions.hex_7b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfRingHom
import Definitions.hex_98.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiabelianIsoOfExtensionIsoStatement
import Definitions.hex_70.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsIsSemiAbelianIsGt
import Definitions.hex_42.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSplitExtDatumOfSplitTorusExtensionStatement
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_f6.hex_90.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPointPrimitiveBundleEqTranslatePpav
import Definitions.hex_ee.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGtDatumBaseChangeMapsStatement
import Definitions.hex_50.hex_80.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AdjointEndomorphismsCubeLBOfDenseFibres
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_7d.hex_15.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushHomBijective
import Definitions.hex_b6.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelFamilyProperExtension
import Definitions.hex_6c.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsProperSemiabelianModel
import Theorems.hex_d6.hex_91.Thm_GlobalTheory_SecRingIso_PresMul_exists_pow
import Theorems.hex_82.hex_3f.Thm_GlobalTheory_UT_WeightValue_exists_pow
import Theorems.hex_04.hex_03.Thm_GlobalTheory_ZH_SecValue_exists_pow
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
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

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
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.BdDim GlobalTheory.CechPic
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.BdDim GlobalTheory.BdDim.UnivExt
theorem _root_.solution {S : Scheme.{0}} (A : Over S) (hA : IsProper A.hom) : ∀ n : ℕ,
    ∃ (Y : Over S) (p : Fin n → (Y ⟶ A)), IsProper Y.hom ∧
      ∀ (T : Over S) (c : Fin n → (T ⟶ A)), ∃ x : T ⟶ Y, ∀ i, x ≫ p i = c i
  := by
  intro n
  induction n with
  | zero =>
    refine ⟨𝟙_ (Over S), Fin.elim0, ?_, fun T c => ⟨toUnit T, fun i => Fin.elim0 i⟩⟩
    show IsProper (𝟙 S)
    infer_instance
  | succ n ih =>
    obtain ⟨Y, p, hY, hu⟩ := ih
    refine ⟨Y ⊗ A, Fin.cons (snd Y A) (fun i => fst Y A ≫ p i), ?_, fun T c => ?_⟩
    · show IsProper (pullback.fst Y.hom A.hom ≫ Y.hom)
      infer_instance
    · obtain ⟨x, hx⟩ := hu T (fun i => c i.succ)
      refine ⟨lift x (c 0), fun i => ?_⟩
      refine Fin.cases ?_ (fun i => ?_) i
      · simp
      · simp [hx]
