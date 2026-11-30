-- Prove2me | solution 1 for GlobalTheory.ChartIndepExpTest.killAddVal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:40:22.571994+00:00
-- url     : https://prove2.me/submissions/87f7d2b7-35b4-4614-a60d-b96529bfb16f

import Mathlib
import Definitions.hex_e5.hex_c9.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpUniqChart
import Definitions.hex_03.hex_45.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ConstantCoeffPolyAdd
import Definitions.hex_8c.hex_94.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpTiePf
import Definitions.hex_5c.hex_5d.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpChartOf
import Definitions.hex_c8.hex_ee.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpActOf
import Definitions.hex_5d.hex_a6.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_LinEig
import Definitions.hex_5f.hex_04.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GaugeUniqPf
import Definitions.hex_a2.hex_16.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_KillAdd
import Definitions.hex_c4.hex_71.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsNabNotIsNablaPin
import Definitions.hex_97.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HarmonicFixedCard
import Definitions.hex_c7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsTorusAndQuotientHom
import Definitions.hex_7c.hex_f6.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ChartIndepTruncOfExpGauge
import Theorems.hex_d8.hex_16.Thm_GlobalTheory_ChartIndepExpTest_psiCover
import Theorems.hex_87.hex_6c.Thm_GlobalTheory_ChartIndepExpTest_eq_sum_quadMat
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_af.hex_42.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_killAddValCol_of
import Theorems.hex_fd.hex_d5.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_prodCol_holds
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ac.hex_6c.Thm_GlobalTheory_FrameBiextId_formalPointSubstitutionSeries_valueAtThreePoints
import Theorems.hex_3c.hex_3f.Thm_GlobalTheory_FrameBiextId_formalPointSubstitutionSeries_valueAtTwoPoints
import Theorems.hex_10.hex_31.Thm_GlobalTheory_FrameBiextId_sq_ac
import Theorems.hex_74.hex_b4.Thm_GlobalTheory_FrameBiextId_sq_gen
import Theorems.hex_b3.hex_6e.Thm_GlobalTheory_GroupRingConst_powChar_apply
import Theorems.hex_ac.hex_cc.Thm_GlobalTheory_GroupRingConst_pt_single
import Theorems.hex_41.hex_d6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_HarmonicEigenCriterion_expS_sum
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_22.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_TB_killAdd_of
import Theorems.hex_ba.hex_92.Thm_ReciprocityTheory_ChartRestriction_G_TB_quadratic_column_derivative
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.FrameBiextId.formalPointSubstitutionSeries_valueAtThreePoints
attribute [local simp] GlobalTheory.FrameBiextId.formalPointSubstitutionSeries_valueAtTwoPoints
attribute [local simp] GlobalTheory.FrameBiextId.sq_ac
attribute [local simp] GlobalTheory.FrameBiextId.sq_gen
attribute [local simp] GlobalTheory.GroupRingConst.powChar_apply
attribute [local simp] GlobalTheory.GroupRingConst.pt_single
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ChartIndepExpTest
open NumberField MvPowerSeries ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
namespace GlobalTheory.ChartIndepExpTest
theorem _root_.solution : KillAddValSt := by
  intro E _ _ _ H Dw l c S _ _ _ k n g q hq0 hq2 hqp a P hP
  have hβ : ∀ i j, quadMat q i j ≠ 0 →
      ((ltIdx Dw).symm j).1 = ComplexEmbedding.conjugate ((ltIdx Dw).symm i).1 := by
    intro i j h
    refine hqp _ _ ?_
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    intro h0
    apply h
    unfold quadMat
    split_ifs
    · exact h0
    · rfl
  let r : Fin n → Fin 1 × Fin (dL Dw) → Fin n × Fin (dL Dw) := fun b p => (b, p.2)
  have hK := killAddValCol_of (TB.killAdd_of TB.quadratic_column_derivative) E H Dw l c S k n
    (∏ b, rename (r b) (g b)) (quadMat q) (psiCover H) hβ a P hP
  have hcq : constantCoeff (-((k : S) • q)) = 0 := by simp [hq0]
  have hexp : ∀ b, rename (r b) (PowerSeries.subst (-((k : S) • q)) (PowerSeries.exp S)) =
      Germ.FB.expS S (rename (r b) (-((k : S) • q))) := by
    intro b
    rw [rename_eq_subst, rename_eq_subst]
    simp only [Germ.FB.expS, PowerSeries.subst_def]
    rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero fun _ => hcq)
      (hasSubst_of_constantCoeff_zero fun _ => by simp)]
  have hsum : ∑ b, rename (r b) (-((k : S) • q)) = -((k : S)) • TB.quadCol (n := n) (quadMat q) := by
    rw [TB.quadCol, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_neg, map_smul, neg_smul]
    congr 2
    conv_lhs => rw [eq_sum_quadMat q hq2]
    rw [map_sum, Fintype.sum_prod_type]
    simp only [map_mul, rename_C, rename_X, r]
  have hprod : ∏ b, rename (r b) (g b * PowerSeries.subst (-((k : S) • q)) (PowerSeries.exp S)) =
      Germ.FB.expS S (-((k : S)) • TB.quadCol (n := n) (quadMat q)) * ∏ b, rename (r b) (g b) := by
    rw [← hsum, GlobalTheory.IndefiniteRowSideFullHecke.HarmonicEigenCriterion.expS_sum _ _ (fun b => by rw [constantCoeff_rename]; exact hcq),
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun b _ => by rw [map_mul, hexp, mul_comm]
  rw [← hprod] at hK
  simpa only [r, prodCol_holds E H Dw S n] using hK
end GlobalTheory.ChartIndepExpTest
