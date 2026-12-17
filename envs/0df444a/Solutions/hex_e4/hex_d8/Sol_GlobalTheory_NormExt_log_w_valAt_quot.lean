-- Prove2me | solution 1 for GlobalTheory.NormExt.log_w_valAt_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:16:17.07997+00:00
-- url     : https://prove2.me/submissions/cca44f3c-d4f3-4033-85c1-51698a01a631

import Mathlib
import Definitions.hex_fb.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducesPl
import Definitions.hex_a1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeModelInducesRootMetric
import Definitions.hex_b2.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometricOfSameNorms
import Definitions.hex_19.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodReductionExtendsRegular
import Definitions.hex_d2.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormShiftRationalMultipleLog
import Definitions.hex_8e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralPointClosureExtension
import Definitions.hex_d1.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LogAbsoluteValueRational
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
import Definitions.hex_2c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FromModelNeg
import Definitions.hex_be.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleFiniteIndex
import Definitions.hex_53.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitAtPointsOverPrimeBound
import Theorems.hex_9f.hex_21.Thm_GlobalTheory_NormExt_unitAt_zpow
import Theorems.hex_c0.hex_62.Thm_GlobalTheory_NormExt_valAt_natCast
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_a3.hex_a8.Thm_GlobalTheory_SmallInduced_valAt_mul
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_7c.hex_10.Thm_GlobalTheory_TrueGeo_Base_valAt_zpow
import Theorems.hex_c6.hex_f9.Thm_GlobalTheory_TrueGeo_OfModel_valAt_mul
import Theorems.hex_ff.hex_71.Thm_GlobalTheory_TrueGeo_ResReg_regAt
import Theorems.hex_17.hex_ae.Thm_GlobalTheory_TrueGeo_Res_valAt_mul
import Theorems.hex_3f.hex_07.Thm_GlobalTheory_TrueGeo_SmallSec_valAt_mul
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
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_4b.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_T0_LocAt_unitAt_zpow
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NormExt
variable {F : Type} [Field F] [NumberField F] {Y : Var F}
namespace GlobalTheory.NormExt
theorem _root_.solution {v : HeightOneSpectrum (𝓞 F)} (e : Ext v) {Z : Scheme.{0}} [IsIntegral Z]
    (y : Sp (AlgebraicClosure F) ⟶ Z) {h : Z.functionField} (hh : UnitAt (below y) h) {p : ℕ}
    (hp : UnitAt (below y) (p : Z.functionField)) (M : ℕ) (n : ℤ) :
    Real.log (e.w (valAt y (h ^ (M : ℤ) * (p : Z.functionField) ^ (-n)))) =
      M * Real.log (e.w (valAt y h)) - n * Real.log (e.w (p : AlgebraicClosure F)) := by
  have h1 := (Base.valAt_zpow y hh).2 (M : ℤ)
  have h2 := (Base.valAt_zpow y hp).2 (-n)
  have hp0 : valAt y (p : Z.functionField) ≠ 0 := (Base.valAt_zpow y hp).1
  have hh0 : valAt y h ≠ 0 := (Base.valAt_zpow y hh).1
  rw [valAt_natCast] at h2 hp0
  rw [SmallSec.valAt_mul (unitAt_zpow hh _).regAt (unitAt_zpow hp _).regAt, h1, h2, map_mul, map_zpow₀, map_zpow₀,
    Real.log_mul (zpow_ne_zero _ (e.w.ne_zero hh0)) (zpow_ne_zero _ (e.w.ne_zero hp0)), Real.log_zpow, Real.log_zpow]
  push_cast
  ring
end GlobalTheory.NormExt
