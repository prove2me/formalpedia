-- Prove2me | solution 1 for GlobalTheory.Discrepancy.discrep_isAt_eq_neg_mult
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T02:06:28.109613+00:00
-- url     : https://prove2.me/submissions/295d9ec5-544c-4f59-be76-f9acada3a214

import Mathlib
import Definitions.hex_d8.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLogMult
import Definitions.hex_ac.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormOrdEqMultOfIsCartierDivisorOfRationalFormStatement
import Definitions.hex_13.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtCoord
import Definitions.hex_f3.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumOrdSubOneLeOrdWedgeDifferentials
import Definitions.hex_3d.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntersectionNumberPullbackProportionalOfProporti
import Definitions.hex_b1.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscrepancyFormulaDivisor
import Theorems.hex_f2.hex_31.Thm_Formalism_HC_D7_ord_eq
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_be.hex_eb.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_ord_eq
import Theorems.hex_87.hex_f6.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_ord_mul
import Theorems.hex_e1.hex_ed.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_ord_pow
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_a3.hex_1d.Thm_GlobalTheory_AffineThickening_Lifts_sub
import Theorems.hex_c8.hex_79.Thm_GlobalTheory_Cartier_CartierDiv_IsEqn_nsmul
import Theorems.hex_c3.hex_95.Thm_GlobalTheory_Cartier_CartierDiv_IsEqn_sub
import Theorems.hex_6c.hex_f1.Thm_GlobalTheory_ChowHt_IsChowFormCycle_nsmul
import Theorems.hex_3a.hex_67.Thm_GlobalTheory_Discrepancy_DivOver_IsAt_ord_eq
import Theorems.hex_00.hex_6b.Thm_GlobalTheory_Discrepancy_DivOver_ord_inv
import Theorems.hex_f8.hex_cc.Thm_GlobalTheory_Discrepancy_DivOver_ord_pow
import Theorems.hex_d8.hex_bd.Thm_GlobalTheory_HasQExpansion_sub
import Theorems.hex_39.hex_20.Thm_GlobalTheory_HermFrame_IsHermFrame_sub
import Theorems.hex_cb.hex_be.Thm_GlobalTheory_HermFrame_IsPosFrame_sub
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_13.hex_3c.Thm_GlobalTheory_KS_IsCob_sub
import Theorems.hex_7d.hex_8f.Thm_GlobalTheory_KS_Sym_Der_sub
import Theorems.hex_8d.hex_0a.Thm_GlobalTheory_ProjVar_Var_HasVal_sub
import Theorems.hex_ee.hex_70.Thm_GlobalTheory_ProjVar_Var_nef_nsmul
import Theorems.hex_65.hex_98.Thm_GlobalTheory_T_formOrd_eq_mult_of_isCartierDivisorOfRationalForm
import Theorems.hex_22.hex_2b.Thm_GlobalTheory_VolBasic_Eff_nsmul
import Theorems.hex_9c.hex_e8.Thm_GlobalTheory_ZH_TwSec_IsProd_sub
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
import Theorems.hex_bd.hex_fb.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_nsmul
import Theorems.hex_ce.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_sub
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub
import Theorems.hex_1e.hex_ff.Thm_ReciprocityTheory_L2DbarEstimates_WeakAdj_sub
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.CechPic GlobalTheory.QCoh GlobalTheory.Discrepancy GlobalTheory.LogPair
set_option autoImplicit false
open GlobalTheory GlobalTheory.Discrepancy
namespace GlobalTheory.Discrepancy
theorem _root_.solution : ∀ (k : Type) [Field k] [CharZero k] (Y : Scheme.{0}) [IsIntegral Y] [IsLocallyNoetherian Y] (q : Y ⟶ Sp k) (n : ℕ) [SmoothOfRelativeDimension n q] (η : RatForms q n), η ≠ 0 → ∀ (K G : CartierDiv Y) (m : ℕ), 0 < m → IsDivOfForm K η → ∀ (E : DivOver q) (w : Y) (g : Y.functionFieldˣ), E.IsAt w → G.IsEqn w g → discrep E η m g = -((G - m • K).mult w : ℚ) / m := by
  intro k _ _ Y _ _ q n _ η hη K G m hm hK E w g hE hg
  obtain ⟨c, hc⟩ := K.exists_isEqn w
  have h1 := (hg.sub (hc.nsmul m)).mult_eq
  rw [← hE.ord_eq, div_eq_mul_inv, E.ord_mul, E.ord_inv, E.ord_pow] at h1
  have h2 := GlobalTheory.T.formOrd_eq_mult_of_isCartierDivisorOfRationalForm k Y q n η hη K hK E w hE
  rw [hc.mult_eq, ← hE.ord_eq] at h2
  have : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [discrep, h1, h2]
  push_cast
  field_simp
  ring
end GlobalTheory.Discrepancy
