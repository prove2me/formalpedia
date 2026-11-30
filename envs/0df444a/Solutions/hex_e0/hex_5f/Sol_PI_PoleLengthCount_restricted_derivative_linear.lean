-- Prove2me | solution 1 for PI.PoleLengthCount.restricted_derivative_linear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:35:28.556113+00:00
-- url     : https://prove2.me/submissions/882573ea-e451-45a6-a21f-15a90335f146

import Definitions.hex_bc.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_Vanish
import Definitions.hex_e4.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_RestrictedDerivativeLinear
import Theorems.hex_e2.hex_35.Thm_PI_PoleLengthCount_algebraMap_Op_mul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_d1.hex_78.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_hasseOp_zero
import Theorems.hex_62.hex_fa.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_hasse_algebraMap_Op
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_49.hex_3a.Thm_PI_HJP_H_mul
import Theorems.hex_5f.hex_9a.Thm_PI_HJP_JHfr_anti
import Theorems.hex_a3.hex_2c.Thm_PI_HJP_sum_eq_degree
import Theorems.hex_82.hex_01.Thm_PI_PoleLengthCount_hasse_preserves_kernel
import Theorems.hex_9c.hex_03.Thm_PI_PoleLengthCount_leading_coeff_eq_zero_of_jet
import Theorems.hex_10.hex_74.Thm_PI_PoleLengthCount_mem_pow_smul_top_iff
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
import Theorems.hex_23.hex_69.Thm_hasse_jid_power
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
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.EtaleWeightGaps Finset.HasAntidiagonal
open PI PI.PoleLengthCount
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}
namespace PI.PoleLengthCount
theorem _root_.solution (G : GlobalFamilyData X ka wL wF) (la : HeightOneSpectrum (𝓞 B.KO)) : LinOp G la := by
  intro k β r x hx hβ
  have hP := hasse_preserves_kernel G la
  set c := algebraMap (Op X la G.N) (Kp X la G.N) r with hc
  have h1 : hasse X la G.w β ((c • x : ↥(HK X la G.w wF)) : Lw X la G.w) ∈ HK X la G.w wF := hP β _ (c • x).2
  have h2 : hasse X la G.w β (x : Lw X la G.w) ∈ HK X la G.w wF := hP β _ x.2
  unfold rD
  rw [dif_pos h1, dif_pos h2]
  show _ = c • toA0K X la G.w wF ⟨_, h2⟩
  rw [← LinearMap.map_smul_of_tower, ← sub_eq_zero, ← map_sub]
  refine leading_coeff_eq_zero_of_jet la G.w _ ?_
  have hA : ∀ (q : Idx D j G.N →₀ ℕ) (a : Op X la G.N), PI.HJP.H X la G.w q
      (algebraMap (Rp X la G.N) (Lw X la G.w) (algebraMap (Op X la G.N) (Rp X la G.N) a)) =
      algebraMap (Rp X la G.N) (Lw X la G.w) (algebraMap (Op X la G.N) (Rp X la G.N) (hasseOp X la G.N q a)) :=
    fun q a => hasse_algebraMap_Op X la G.w q a
  have e0 : ((c • x : ↥(HK X la G.w wF)) : Lw X la G.w) =
      algebraMap (Rp X la G.N) (Lw X la G.w) (algebraMap (Op X la G.N) (Rp X la G.N) r) * (x : Lw X la G.w) :=
    (algebraMap_Op_mul la G.w r x).symm
  show PI.HJP.H X la G.w β ((c • x : ↥(HK X la G.w wF)) : Lw X la G.w) -
    c • PI.HJP.H X la G.w β (x : Lw X la G.w) ∈ JHfr X la G.w wF 1
  rw [e0, PI.HJP.H_mul]
  simp only [hA, algebraMap_Op_mul la G.w]
  have hmem : ((0 : Idx D j G.N →₀ ℕ), β) ∈ antidiagonal β := by simp
  rw [← Finset.add_sum_erase _ _ hmem, hasseOp_zero, add_sub_cancel_left]
  refine Submodule.sum_mem _ fun q hq => ?_
  obtain ⟨hne, hq⟩ := Finset.mem_erase.1 hq
  rw [mem_antidiagonal] at hq
  have hq1 : q.1 ≠ 0 := by
    rintro h0
    apply hne
    ext1
    · exact h0
    · simpa [h0] using hq
  have hdeg : Finsupp.degree q.2 < k := by
    have e1 : Finsupp.degree β = Finsupp.degree q.1 + Finsupp.degree q.2 := by rw [← hq, map_add]
    have e2 : Finsupp.degree q.1 ≠ 0 := fun h => hq1 ((Finsupp.degree_eq_zero_iff q.1).1 h)
    rw [PI.HJP.sum_eq_degree] at hβ
    omega
  refine Submodule.smul_mem _ _ ?_
  show hasse X la G.w q.2 (x : Lw X la G.w) ∈ _
  have h3 := hasse_jid_power X la G.w wF q.2 k _ ((mem_pow_smul_top_iff la G.w).1 hx)
  rw [PI.HJP.sum_eq_degree] at h3
  exact PI.HJP.JHfr_anti X la G.w wF (by omega) h3
end PI.PoleLengthCount
