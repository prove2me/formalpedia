-- Prove2me | solution 1 for Formalism.L2.KerInert.Jet.beJet_of_prop_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:37:23.322084+00:00
-- url     : https://prove2.me/submissions/cbbe37cd-0284-4b2f-8408-ccaa73f7fff0

import Mathlib
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_3b.hex_21.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementZ
import Definitions.hex_d1.hex_71.Def_Formalism_LocalToGlobal_InertKernelTheory_Adm11OfBeProp
import Definitions.hex_89.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EnInParamKProd
import Definitions.hex_44.hex_75.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_WittTeichmullerRoot
import Definitions.hex_12.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_CoeffPowEqZeroOfCc
import Definitions.hex_88.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_DegreeLeOfMemAntidiagonal
import Definitions.hex_4c.hex_7f.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_HurwitzSubstituteTwoSeries
import Theorems.hex_a9.hex_eb.Thm_Formalism_L2_KerInert_Jet_fc_zero
import Theorems.hex_8c.hex_a7.Thm_Formalism_L2_KerInert_Jet_fc_coeff_pderiv
import Theorems.hex_a7.hex_25.Thm_Formalism_L2_KerInert_Jet_hur_cc
import Theorems.hex_3d.hex_f8.Thm_Formalism_L2_KerInert_Jet_hur_zero
import Theorems.hex_50.hex_99.Thm_Formalism_L2_KerInert_Jet_hur_X
import Theorems.hex_c7.hex_56.Thm_Formalism_L2_KerInert_Jet_hur_pderiv
import Theorems.hex_cd.hex_2d.Thm_Formalism_L2_KerInert_Jet_hur_subst
import Theorems.hex_c3.hex_0e.Thm_Formalism_L2_KerInert_Jet_mem_Wr
import Theorems.hex_1f.hex_03.Thm_Formalism_L2_KerInert_Jet_hur_of_simeq
import Theorems.hex_cd.hex_a9.Thm_Formalism_L2_KerInert_Jet_second_deriv_additive_first
import Theorems.hex_22.hex_f4.Thm_Formalism_L2_KerInert_Jet_second_deriv_additive_second
import Theorems.hex_df.hex_98.Thm_Formalism_L2_KerInert_Jet_restr
import Theorems.hex_61.hex_f8.Thm_Formalism_L2_KerInert_Jet_conj_dd
import Theorems.hex_5b.hex_59.Thm_Formalism_L2_KerInert_Jet_decomp
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.Jet
open MvPowerSeries Finset Formalism.MainNotions.G Formalism.BasicNotions Formalism.MainNotions.FormalGroupSystem
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [Fact p.Prime]
local notation "KK" => K0 p
namespace Formalism.L2.KerInert.Jet
theorem _root_.solution (hα : ∃ α : WW p, (sigW p)^[2] α = α ∧ IsUnit (α - sigW p α))
    {be : MvPowerSeries (Fin 2) KK} (h : BeProp p be)
    (hconj : ∀ α : WW p, (sigW p)^[2] α = α →
      Simeq p (sub2 p be (C (algebraMap (WW p) KK α) * X 0) (X 1) : MvPowerSeries (Fin 2) KK)
        (sub2 p be (X 0) (C (algebraMap (WW p) KK (sigW p α)) * X 1))) : BeJetInt p be := by
  classical
  have hcc : constantCoeff be = 0 := by
    by_contra hc
    have := h.ab 0 (by rwa [coeff_zero_eq_constantCoeff_apply])
    simp at this
  have h00 : Hur (Wr p) (pderiv KK 0 (pderiv KK 0 be)) := by
    have H := hur_pderiv _ (hur_pderiv _ (hur_of_simeq h.add1) 1) 0
    rw [second_deriv_additive_first] at H
    have hb0 : ∀ j, constantCoeff ((![X 0, 0, X 1] : Fin 3 → MvPowerSeries (Fin 2) KK) j) = 0 := by
      intro j; fin_cases j <;> simp
    have hb : HasSubst (![X 0, 0, X 1] : Fin 3 → MvPowerSeries (Fin 2) KK) := hasSubst_of_constantCoeff_zero hb0
    have := hur_subst (Wr p) hb0 (by intro j; fin_cases j <;> simp [hur_X, hur_zero]) H
    rwa [restr _ _ _ _ (by simp) (by simp) hb0 (by rw [subst_add hb, subst_X hb, subst_X hb]; simp)
      (by rw [subst_X hb]; simp)] at this
  have h11 : Hur (Wr p) (pderiv KK 1 (pderiv KK 1 be)) := by
    have H := hur_pderiv _ (hur_pderiv _ (hur_of_simeq h.add2) 2) 1
    rw [second_deriv_additive_second] at H
    have hb0 : ∀ j, constantCoeff ((![X 0, X 1, 0] : Fin 3 → MvPowerSeries (Fin 2) KK) j) = 0 := by
      intro j; fin_cases j <;> simp
    have hb : HasSubst (![X 0, X 1, 0] : Fin 3 → MvPowerSeries (Fin 2) KK) := hasSubst_of_constantCoeff_zero hb0
    have := hur_subst (Wr p) hb0 (by intro j; fin_cases j <;> simp [hur_X, hur_zero]) H
    rwa [restr _ _ _ _ (by simp) (by simp) hb0 (by rw [subst_X hb]; simp)
      (by rw [subst_add hb, subst_X hb, subst_X hb]; simp)] at this
  have h01 : constantCoeff (pderiv KK 0 (pderiv KK 1 be)) ∈ Wr p := by
    obtain ⟨α, hα2, u, hu⟩ := hα
    have hc := hur_cc _ (hur_pderiv _ (hur_pderiv _ (hur_of_simeq (hconj α hα2)) 1) 0)
    rw [conj_dd, ← map_sub, ← hu] at hc
    have e : constantCoeff (pderiv KK 0 (pderiv KK 1 be)) =
        constantCoeff (pderiv KK 0 (pderiv KK 1 be)) * algebraMap (WW p) KK (u : WW p) *
          algebraMap (WW p) KK ((u⁻¹ : (WW p)ˣ) : WW p) := by
      rw [mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]
    rw [e]
    exact (Wr p).mul_mem hc (mem_Wr p _)
  refine ⟨hcc, fun n => ?_⟩
  suffices hs : fc n * coeff n be ∈ Wr p by
    obtain ⟨y, hy⟩ := hs
    exact ⟨y, by rw [hy]; simp [fc]⟩
  by_cases hz : n 0 = 0 ∨ n 1 = 0
  · have : coeff n be = 0 := by
      by_contra hc
      have := h.ab n hc
      omega
    rw [this, mul_zero]
    exact (Wr p).zero_mem
  · push Not at hz
    by_cases h2 : 2 ≤ n 0
    · have e1 := decomp n 0 hz.1
      have hm : (n - Finsupp.single 0 1 : Fin 2 →₀ ℕ) 0 ≠ 0 := by simp; omega
      have e2 := decomp (n - Finsupp.single 0 1) 0 hm
      rw [e1, ← fc_coeff_pderiv, e2, ← fc_coeff_pderiv]
      exact h00 _
    · by_cases h2' : 2 ≤ n 1
      · have e1 := decomp n 1 hz.2
        have hm : (n - Finsupp.single 1 1 : Fin 2 →₀ ℕ) 1 ≠ 0 := by simp; omega
        have e2 := decomp (n - Finsupp.single 1 1) 1 hm
        rw [e1, ← fc_coeff_pderiv, e2, ← fc_coeff_pderiv]
        exact h11 _
      · have en : n = (0 + Finsupp.single 0 1) + Finsupp.single 1 1 := by
          ext x
          fin_cases x <;> simp <;> omega
        rw [en, ← fc_coeff_pderiv, ← fc_coeff_pderiv, fc_zero, one_mul, coeff_zero_eq_constantCoeff_apply]
        exact h01
end Formalism.L2.KerInert.Jet
