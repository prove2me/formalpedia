-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.bc_lintegral_S_pow_AB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:18:36.721686+00:00
-- url     : https://prove2.me/submissions/10c4be2c-2d14-4fa4-8d76-88d2f2a39c4c

import Definitions.hex_f4.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDefs
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_53.hex_b6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBeConvA
import Theorems.hex_2e.hex_05.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_bc_gN_pos_of_ne
import Theorems.hex_0e.hex_72.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_bc_measurable_invM
import Theorems.hex_8d.hex_47.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_bc_measurable_pow
import Theorems.hex_9b.hex_dd.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_bc_continuous_mulM
import Theorems.hex_cd.hex_bc.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_bc_isHaarOn_sigmaFinite
import Theorems.hex_32.hex_66.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_bc_isHaarOn_ae_mem
import Theorems.hex_9a.hex_8e.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_bc_ae_prod_and
import Theorems.hex_3b.hex_50.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_bc_lintegral_pow_ne_zero
import Theorems.hex_c1.hex_98.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_bc_pow_zero
import Theorems.hex_ec.hex_03.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_norm_power_product_lower_bound
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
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
open MeasureTheory Matrix
open scoped ENNReal NNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Mult1
theorem _root_.solution (hM : UnitaryGroupStructuralFacts) {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] (D : RealPlaceData k r Wp Wq) (hW : D.μW' = D.μW) :
    (∫⁻ p : Mt k r × Mt k r, bcPow (AB k r) (mulM (p.2, p.1)) ∂(D.μW.prod D.μN)) < ∞ := by
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hGI, hGL, -, -, -, hCG, -, -, -, -, -, -, -⟩,
    -, -, -, -, -, -, -, -, -, -, -, -, -, hINB, -, -, -⟩ := hM
  obtain ⟨c, ⟨hc, hF⟩, -⟩ := hINB k r Wp Wq D
  set A := AB k r with hAdef
  have hA0 : 0 ≤ A := by
    rw [hAdef]
    unfold AB
    positivity
  have hA : A ≠ 0 := by
    rw [hAdef]
    unfold AB
    positivity
  have _ := bc_isHaarOn_sigmaFinite D.haarW
  have _ := bc_isHaarOn_sigmaFinite D.haarN
  have _ := bc_isHaarOn_sigmaFinite D.haarW'
  let f : Mt k r → ℝ≥0∞ := bcPow A
  have hfm : Measurable f := bc_measurable_pow A
  let Fa : Mt k r × Mt k r → Mt k r := fun p => mulM (invM p.1, invM p.2)
  let Gb : Mt k r × Mt k r → Mt k r := fun p => mulM (p.2, p.1)
  have hFa : Measurable Fa := bc_continuous_mulM.measurable.comp (bc_measurable_invM.prodMap bc_measurable_invM)
  have hGb : Measurable Gb := bc_continuous_mulM.measurable.comp measurable_swap
  have hae1 : ∀ᵐ p ∂(D.μW.prod D.μN), (Matrix.of p.1 : Mat k r) ∈ UWset k r D.z ∧
      (Matrix.of p.2 : Mat k r) ∈ Nset k r :=
    bc_ae_prod_and (bc_isHaarOn_ae_mem D.haarW) (bc_isHaarOn_ae_mem D.haarN)
  have hae2 : ∀ᵐ p ∂(D.μW'.prod D.μN), (Matrix.of p.1 : Mat k r) ∈ UWset k r D.z' ∧
      (Matrix.of p.2 : Mat k r) ∈ Nset k r :=
    bc_ae_prod_and (bc_isHaarOn_ae_mem D.haarW') (bc_isHaarOn_ae_mem D.haarN)
  have haeSS := bc_ae_prod_and (μ := D.μW.prod D.μN) (ν := D.μW'.prod D.μN) hae1 hae2
  have hunitG : ∀ x ∈ GV k r, IsUnit x := fun x hx =>
    (Matrix.isUnit_iff_isUnit_det x).mpr ((hCG k r).unit x hx)
  have hL : (∫⁻ p, f (Fa p) ∂(D.μW.prod D.μN)) ≠ 0 := by
    refine bc_lintegral_pow_ne_zero hGL ?_ Fa hFa ?_ A
    · rw [← Measure.measure_univ_ne_zero, ← Set.univ_prod_univ, Measure.prod_prod]
      exact mul_ne_zero (Measure.measure_univ_ne_zero.mpr D.haarW.ne_zero)
        (Measure.measure_univ_ne_zero.mpr D.haarN.ne_zero)
    · filter_upwards [hae1] with p hp
      exact (hCG k r).mul_mem _ ((hCG k r).inv_mem _ hp.1.1) _ ((hCG k r).inv_mem _ hp.2.1)
  have hlow : ∀ g : Mat k r, g ≠ 0 →
      f g * ((∫⁻ p, f (Fa p) ∂(D.μW.prod D.μN)) * ∫⁻ p, f (Gb p) ∂(D.μW'.prod D.μN)) ≤
        ∫⁻ p, f (sgs p g) ∂((D.μW.prod D.μN).prod (D.μW'.prod D.μN)) := by
    intro g hg
    have hprod : ∫⁻ z, f (Fa z.1) * f (Gb z.2) ∂((D.μW.prod D.μN).prod (D.μW'.prod D.μN)) =
        (∫⁻ p, f (Fa p) ∂(D.μW.prod D.μN)) * ∫⁻ p, f (Gb p) ∂(D.μW'.prod D.μN) :=
      lintegral_prod_mul (hfm.comp hFa).aemeasurable (hfm.comp hGb).aemeasurable
    have hcm : ∫⁻ z, f g * (f (Fa z.1) * f (Gb z.2)) ∂((D.μW.prod D.μN).prod (D.μW'.prod D.μN)) =
        f g * ∫⁻ z, f (Fa z.1) * f (Gb z.2) ∂((D.μW.prod D.μN).prod (D.μW'.prod D.μN)) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    refine (congrArg (f g * ·) hprod.symm).trans_le (hcm.symm.trans_le (lintegral_mono_ae ?_))
    filter_upwards [haeSS] with p hp
    have ha : IsUnit ((Matrix.of p.1.1 : Mat k r)⁻¹ * (Matrix.of p.1.2 : Mat k r)⁻¹) :=
      hunitG _ ((hCG k r).mul_mem _ ((hCG k r).inv_mem _ hp.1.1.1) _ ((hCG k r).inv_mem _ hp.1.2.1))
    have hb : IsUnit ((Matrix.of p.2.2 : Mat k r) * (Matrix.of p.2.1 : Mat k r)) :=
      hunitG _ ((hCG k r).mul_mem _ hp.2.2.1 _ hp.2.1.1)
    have hs : sgs p g = (Matrix.of p.1.1 : Mat k r)⁻¹ * (Matrix.of p.1.2 : Mat k r)⁻¹ * g *
        ((Matrix.of p.2.2 : Mat k r) * Matrix.of p.2.1) := by
      simp only [sgs, Matrix.mul_assoc]
    exact (norm_power_product_lower_bound ha hb hg hA0).trans_eq (congrArg f hs.symm)
  by_contra hK
  rw [not_lt, top_le_iff] at hK
  have hK' : ∫⁻ p, f (Gb p) ∂(D.μW'.prod D.μN) = ⊤ := by
    rw [hW]
    exact hK
  have hGfin : ∫⁻ g, f g ∂D.μG < ⊤ := hGI k r D.μG A D.haarG le_rfl
  have hGne : ∫⁻ g, f g ∂D.μG ≠ 0 :=
    bc_lintegral_pow_ne_zero hGL D.haarG.ne_zero id measurable_id (bc_isHaarOn_ae_mem D.haarG) A
  let h : (Fin r → ℂ) × ℂ → ℝ≥0∞ := fun q => ENNReal.ofReal (bcWeight k r (Tz k r D.z) (Tz k r D.z') q) *
      ∫⁻ p, f (sgs p (bigCell k r q.1 (D.μsec q.2))) ∂((D.μW.prod D.μN).prod (D.μW'.prod D.μN))
  have hIF : c • ∫⁻ g, f g ∂D.μG = ∫⁻ q, h q := by
    rw [← lintegral_smul_measure]
    exact hF f hfm
  have h2 : ∀ q, h q = 2 * h q := by
    intro q
    by_cases hw : ENNReal.ofReal (bcWeight k r (Tz k r D.z) (Tz k r D.z') q) = 0
    · simp only [h, hw, zero_mul, mul_zero]
    by_cases hb0 : bigCell k r q.1 (D.μsec q.2) = 0
    · have hz : ∀ p, f (sgs p (bigCell k r q.1 (D.μsec q.2))) = 0 := by
        intro p
        rw [hb0]
        simp only [sgs, Matrix.mul_zero, Matrix.zero_mul]
        exact bc_pow_zero hA
      simp only [h, hz, lintegral_zero, mul_zero]
    · have hpos : f (bigCell k r q.1 (D.μsec q.2)) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (bc_gN_pos_of_ne hb0) _)).ne'
      have hinf := hlow _ hb0
      rw [hK', ENNReal.mul_top hL, ENNReal.mul_top hpos, top_le_iff] at hinf
      show ENNReal.ofReal _ * _ = 2 * (ENNReal.ofReal _ * _)
      rw [hinf, ENNReal.mul_top hw, ENNReal.mul_top two_ne_zero]
  have hfin : ∫⁻ q, h q ≠ ⊤ := by
    rw [← hIF, ENNReal.smul_def, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top hGfin.ne
  have hdouble : ∫⁻ q, h q = 2 * ∫⁻ q, h q := by
    rw [← lintegral_const_mul' 2 h (by norm_num)]
    exact lintegral_congr fun q => h2 q
  have hzero : ∫⁻ q, h q = 0 := by
    have ht : (∫⁻ q, h q).toReal = 2 * (∫⁻ q, h q).toReal := by
      conv_lhs => rw [hdouble]
      simp [ENNReal.toReal_mul]
    have h0 : (∫⁻ q, h q).toReal = 0 := by linarith
    rcases (ENNReal.toReal_eq_zero_iff _).mp h0 with h0 | h0
    · exact h0
    · exact absurd h0 hfin
  rw [← hIF, ENNReal.smul_def, smul_eq_mul] at hzero
  rcases mul_eq_zero.mp hzero with h0 | h0
  · exact hc.ne' (ENNReal.coe_eq_zero.mp h0)
  · exact hGne h0
end ReciprocityTheory.ChartRestriction.DS.Mult1
