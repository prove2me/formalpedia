-- Prove2me | solution 1 for GlobalTheory.ProjPos.eq_zero_of_dirDer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T02:40:41.276941+00:00
-- url     : https://prove2.me/submissions/5325fa0f-a1bd-4309-9272-d06a0b1e761b

import Mathlib
import Definitions.hex_cf.hex_91.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LinearIndependentVecC
import Definitions.hex_ce.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrictPosOfExists
import Definitions.hex_9a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConjFsBasisOfUnitary
import Definitions.hex_a9.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartDirectionalDerivativeRegularCoordinate
import Theorems.hex_ff.hex_1b.Thm_GlobalTheory_ProjPos_dirDer_mul
import Theorems.hex_aa.hex_b5.Thm_GlobalTheory_ProjPos_dirDer_res
import Theorems.hex_69.hex_96.Thm_GlobalTheory_ProjPos_chartDirectionalDerivativeRegular_coordinate
import Theorems.hex_e3.hex_ff.Thm_GlobalTheory_AffineThickening_Lifts_mul_zero
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen
import Theorems.hex_13.hex_95.Thm_GlobalTheory_AmpleSpread_exists_basicOpen_le
import Theorems.hex_a5.hex_93.Thm_GlobalTheory_CxPts_ev_eq
import Theorems.hex_d1.hex_a1.Thm_GlobalTheory_CxPts_ev_res
import Theorems.hex_d0.hex_ef.Thm_GlobalTheory_CxPts_mem_ptsIn
import Theorems.hex_42.hex_36.Thm_GlobalTheory_CxPts_mem_ptsIn_basicOpen
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_FibreFlat_FlatOver_source
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_cd.hex_46.Thm_GlobalTheory_IsInvariantSection_basicOpen_le
import Theorems.hex_c9.hex_62.Thm_GlobalTheory_KS_Exist_ev_eq
import Theorems.hex_44.hex_8d.Thm_GlobalTheory_KS_PtDual_ev_res
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_4e.hex_19.Thm_GlobalTheory_OneBasis_ShortSum_surj
import Theorems.hex_d8.hex_52.Thm_GlobalTheory_PsiAbelian_ev_res
import Theorems.hex_54.hex_b7.Thm_GlobalTheory_PsiScalUnit_ev_eq
import Theorems.hex_c6.hex_14.Thm_GlobalTheory_SS_WtRat_ev_res
import Theorems.hex_1d.hex_a1.Thm_GlobalTheory_SegreCoord_ev_eq
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_3b.hex_8b.Thm_GlobalTheory_TorusConst_ev_eq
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
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.L2DbarEstimates
open GlobalTheory.Points GlobalTheory.ChartGlue GlobalTheory.CxPts GlobalTheory.ProjSpace
open scoped Matrix
open GlobalTheory GlobalTheory.ProjPos
variable {k : Type} [CommRing k] {Y : Scheme.{0}} {p : Y ⟶ Sp k} {σ : k →+* ℂ} {D : ℕ}
  {c : AlgChart p σ D} {y : CxPts p σ} {W : Y.Opens} {ξ : V D}
namespace GlobalTheory.ProjPos
theorem _root_.solution (hy : y ∈ c.e.source) (hW : y ∈ ptsIn p σ W) (hU : IsAffineOpen W)
    (h0 : ∀ f : Γ(Y, W), dirDer c y ξ f = 0) : ξ = 0 := by
  ext b
  obtain ⟨h, hhW, hh⟩ := hU.exists_basicOpen_le (V := c.U) ⟨_, mem_ptsIn.1 (c.source_subset hy)⟩ (mem_ptsIn.1 hW)
  have hB : y ∈ ptsIn p σ (Y.basicOpen h) := mem_ptsIn.2 hh
  have := hU.isLocalization_basicOpen h
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj h (resG Y hhW (c.x b))
  have ha' : resG Y hhW (c.x b) * resG Y (Y.basicOpen_le h) (h ^ n) = resG Y (Y.basicOpen_le h) a := by
    rw [map_pow]; exact ha
  have e := congrArg (dirDer c y ξ) ha'
  rw [dirDer_mul hy hB, dirDer_res _ hy hB, dirDer_res _ hy hB, dirDer_res _ hy hB, h0, h0, chartDirectionalDerivativeRegular_coordinate hy, mul_zero,
    zero_add, ev_res _ hB, ev_eq hW, map_pow, ← ev_eq] at e
  exact (mul_eq_zero.1 e).resolve_left (pow_ne_zero n ((mem_ptsIn_basicOpen hW h).1 hB))
end GlobalTheory.ProjPos
