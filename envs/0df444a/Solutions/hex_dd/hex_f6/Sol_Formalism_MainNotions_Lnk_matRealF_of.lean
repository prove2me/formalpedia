-- Prove2me | solution 1 for Formalism.MainNotions.Lnk.matRealF_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:33:02.646548+00:00
-- url     : https://prove2.me/submissions/4c38cf42-04cf-4096-82be-1381d81b1c30

import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_76.hex_2f.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_OneLeThresholdMulPowers
import Definitions.hex_39.hex_f3.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_WeightedSlopeExcessDecomposition
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_13.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_ZetaZeroFreeRegion
import Definitions.hex_c1.hex_b5.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_ZetaZeroFreeRegion
import Definitions.hex_35.hex_d3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_CMFieldLemmas
import Definitions.hex_be.hex_ca.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_RamificationTwoAndConjugationAtQAndD
import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_83.hex_fc.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_LipschitzWeightAndMinimum
import Definitions.hex_83.hex_4f.Def_Development_AutomorphicArithmetic_ConductorsKronecker_dataField
import Definitions.hex_d8.hex_ae.Def_Development_AutomorphicArithmetic_ConductorsKronecker_Imports
import Definitions.hex_a0.hex_41.Def_Development_AutomorphicArithmetic_ConductorsKronecker_kronecker
import Definitions.hex_d8.hex_0b.Def_Development_AutomorphicArithmetic_ConductorsKronecker_RecSurj
import Definitions.hex_ee.hex_30.Def_Development_AutomorphicArithmetic_ConductorsKronecker_InertiaD
import Definitions.hex_c9.hex_1d.Def_Development_AutomorphicArithmetic_ConductorsKronecker_ChCond
import Definitions.hex_e5.hex_5a.Def_Development_AutomorphicArithmetic_ConductorsKronecker_IsInertIff
import Definitions.hex_88.hex_cb.Def_Development_AutomorphicArithmetic_PrimitiveCosets_hostFactsS
import Definitions.hex_66.hex_ea.Def_Development_AutomorphicArithmetic_DedekindLFunctions_LandauTheorems_ChBalance
import Definitions.hex_c6.hex_df.Def_Lemmata_GeneralBFactLeftBisAlt_Imports
import Definitions.hex_86.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_TopDensityNGeSixteen
import Theorems.hex_ef.hex_fe.Thm_Formalism_MainNotions_Lnk_le_sq_of_sqrt_le
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_5d.hex_3c.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_b0
import Theorems.hex_86.hex_64.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_hsg
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_32.hex_f8.Thm_Formalism_MainNotions_Lnk_ev_pow_le_exp
import Theorems.hex_72.hex_7d.Thm_Formalism_MainNotions_Lnk_fam_eps_pos
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_bf.hex_0e.Thm_P2M_UpperTheory_Comparison__hostFactsS_fb5313d5199c
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_07.hex_42.Thm_UpperTheory_GL_dataField
import Theorems.hex_ca.hex_80.Thm_UpperTheory_GL_kronecker
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.HN Formalism.LFunctionChainParameters.MatrixLatticeEstimates NumberField Matrix Module
namespace Formalism.MainNotions.Lnk
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (CH : ℝ) (hCH : 0 ≤ CH) (h : MatSF Fm) : MatRealF Fm CH := by
  have heps := fam_eps_pos Fm
  obtain ⟨a0, h⟩ := h
  obtain ⟨a1, hev⟩ := ev_pow_le_exp 1 (eps / 8) (CH + 1) one_pos (by positivity)
  refine ⟨18 + |a0| + |a1|, fun x hx => ?_⟩
  have b0 := abs_nonneg a0
  have b1 := abs_nonneg a1
  have hx18 : (18 : ℝ) ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have e0' : x ≥ a0 := by linarith [le_abs_self a0]
  have e1' : x ≥ a1 := by linarith [le_abs_self a1]
  have hp := hev x e1' (by linarith)
  rw [one_mul] at hp
  set E : ℝ := Real.exp (-(x ^ (eps / 8))) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hxC : 0 < x ^ CH := Real.rpow_pos_of_pos hx0 _
  have hxC1 : 1 ≤ x ^ CH := Real.one_le_rpow (by linarith) hCH
  have hsg : x ^ (-CH) = (x ^ CH)⁻¹ := Real.rpow_neg hx0.le CH

  have hkey : E * (x ^ CH * x) ≤ 1 := by
    have h1 : x ^ (CH + 1) = x ^ CH * x := by rw [Real.rpow_add hx0, Real.rpow_one]
    rw [h1] at hp
    have h2 : E * Real.exp (x ^ (eps / 8)) = 1 := by rw [hE, ← Real.exp_add]; simp
    calc E * (x ^ CH * x) ≤ E * Real.exp (x ^ (eps / 8)) := mul_le_mul_of_nonneg_left hp hE0.le
      _ = 1 := h2
  have hEx : E * x ^ CH ≤ 1 / 18 := by
    have h3 : E * x ^ CH * 18 ≤ E * x ^ CH * x := mul_le_mul_of_nonneg_left hx18 (by positivity)
    have h4 : E * x ^ CH * x = E * (x ^ CH * x) := by ring
    linarith
  have hE18 : E ≤ 1 / 18 := by
    have : E * 1 ≤ E * x ^ CH := mul_le_mul_of_nonneg_left hxC1 hE0.le
    linarith
  have hEsg : E ≤ x ^ (-CH) / 2 := by
    rw [hsg]
    have h5 : E = (E * x ^ CH) * (x ^ CH)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hxC.ne', mul_one]
    have h6 : (E * x ^ CH) * (x ^ CH)⁻¹ ≤ (1 / 18) * (x ^ CH)⁻¹ :=
      mul_le_mul_of_nonneg_right hEx (inv_nonneg.mpr hxC.le)
    have h7 : 0 ≤ (x ^ CH)⁻¹ := inv_nonneg.mpr hxC.le
    rw [h5]
    linarith
  have hs1 : Real.sqrt (E ^ 2) = E := Real.sqrt_sq hE0.le
  have hs2 : Real.sqrt (2 * E ^ 2) ≤ 2 * E := by
    calc Real.sqrt (2 * E ^ 2) ≤ Real.sqrt ((2 * E) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg E])
      _ = 2 * E := Real.sqrt_sq (by positivity)
  refine ⟨E ^ 2, 2 * E ^ 2, by positivity, by nlinarith, by positivity, by nlinarith, ?_, fun i => ?_⟩
  · rw [hs1]
    calc (3 * E + 4 * Real.sqrt (2 * E ^ 2)) * x ^ CH ≤ (3 * E + 4 * (2 * E)) * x ^ CH :=
          mul_le_mul_of_nonneg_right (by linarith) hxC.le
      _ = 11 * (E * x ^ CH) := by ring
      _ ≤ 1 := by linarith
  · obtain ⟨η0, η1, e0, de, g1, g2, g3, g4, g5, g6, g7, κ₁, i1, i2, v, Y, Y', Ball, γ, ιf, i3, i4, Bf, Vr, m1, m2, m3, m4,
      m5, m6, m7, m8, m9, m10⟩ := h x e0' i
    have hRs : 0 ≤ RsG ιf := by unfold RsG; exact Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
    exact ⟨κ₁, i1, i2, v, Y, Y', Ball, γ, ιf, i3, i4, Bf, Vr, η0, η1, e0, m1, m2, m3, m4, m5, m6, m7, m8, g1,
      le_trans g2 hEsg, le_trans g3 hEsg, g4, le_trans g5 hEsg, by have := le_sq_of_sqrt_le g4 g5; linarith,
      le_trans m9 (mul_le_mul_of_nonneg_right (le_sq_of_sqrt_le g6 g7) hRs), m10⟩
end Formalism.MainNotions.Lnk
