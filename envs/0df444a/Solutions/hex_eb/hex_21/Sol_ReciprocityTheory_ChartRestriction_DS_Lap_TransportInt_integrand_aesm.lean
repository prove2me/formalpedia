-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.TransportInt.integrand_aesm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T15:34:19.520523+00:00
-- url     : https://prove2.me/submissions/7be53a6b-5185-406c-be2d-32ca6c1a392e

import Definitions.hex_cd.hex_9b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_Transport
import Definitions.hex_7d.hex_d0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_IfaceSt
import Definitions.hex_a8.hex_0c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_ProductBoundOfFactorBounds
import Definitions.hex_4a.hex_51.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_LholClmEventually
import Definitions.hex_5c.hex_4b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_TransportIntA
import Definitions.hex_12.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_TransportInt
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b2.hex_33.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uh_mul
import Theorems.hex_e8.hex_f5.Thm_PI_UnitaryGroupMassFormula_PolyCoef_IsPD_mul
import Theorems.hex_6e.hex_fd.Thm_PI_UnitaryGroupMassFormula_PolyCoef_Sep_mul
import Theorems.hex_2b.hex_57.Thm_ReciprocityTheory_ChartRestriction_DS_IsSmoothVecU_smul
import Theorems.hex_22.hex_0e.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_N_IsShear_comp
import Theorems.hex_0d.hex_25.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_DecA_inv_mem
import Theorems.hex_98.hex_cb.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_ColStd_mul
import Theorems.hex_f8.hex_a1.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_MidM_mul
import Theorems.hex_af.hex_ea.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_uh_det
import Theorems.hex_da.hex_ea.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_uh_inv_eq
import Theorems.hex_6c.hex_c7.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_uh_mul
import Theorems.hex_60.hex_a3.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_uw_eq_frame
import Theorems.hex_e3.hex_3b.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Transport_n_closedSubgroup
import Theorems.hex_01.hex_eb.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Transport_uh_facts
import Theorems.hex_6e.hex_c8.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Transport_uh_mul
import Theorems.hex_1e.hex_9b.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Transport_uw_closedSubgroup
import Theorems.hex_d3.hex_26.Thm_ReciprocityTheory_ChartRestriction_DS_S7_psiM_continuousOn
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
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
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
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open Formalism.QuantumDeterminants
open ReciprocityTheory.ChartRestriction.DS.Lap.TransportInt
namespace ReciprocityTheory.ChartRestriction.DS.Lap.TransportInt
theorem _root_.solution {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool} {lam : Fin (2 * r + k + 1) → ℝ}
    {u : Fin k → ℝ} {Vp : Type*} [NormedAddCommGroup Vp] [InnerProductSpace ℂ Vp] [CompleteSpace Vp]
    (T : S7.KType ε (lowK ε lam)) {μ : Fin (2 * r + k + 1) → ℤ} (hμ : S7.IsMu lam μ)
    {P : Mat k r} (hP : Formalism.MainNotions.S.IsCayley k r ε P)
    {z : Fin (2 * r + k + 1) → ℂ} {c : Fin r → ℂ} {π : Mat k r → (Vp →L[ℂ] Vp)} {μW μN : Measure (Mt k r)}
    (hB : IsBData z c u π μW μN) (v₁ v₂ : T.V) (ξ : Vp) {x₀ x : Mat k r}
    (hx₀ : x₀ ∈ UH (Hpk k r)) (hx : x ∈ UH (Hpk k r)) :
    AEStronglyMeasurable (fun p : Mt k r × Mt k r =>
      psiCoef T μ P v₁ v₂ (x₀⁻¹ * (Matrix.of p.1 * Matrix.of p.2 * x)) •
        chiInv (Formalism.MainNotions.S.psiGen k r z c) π (Matrix.of p.1) (Matrix.of p.2) ξ) (μW.prod μN) := by
  obtain ⟨hz, hT, hc, hπ, hW, hN⟩ := hB
  obtain ⟨g, hg, hρ⟩ := hπ
  have hgd : IsUnit g.det := TransportGeo.uh_det hg.1
  let β : Mat k r → Matrix (Fin k) (Fin k) ℂ := fun h i j =>
    (g⁻¹ * h * g) ⟨r + i.val, by omega⟩ ⟨r + j.val, by omega⟩
  have hβc : Continuous β := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    exact (continuous_apply _).comp ((continuous_apply _).comp
      ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const))
  have hblk : ∀ h₀ : Matrix (Fin k) (Fin k) ℂ, β (g * Formalism.MainNotions.S.blockW k r h₀ * g⁻¹) = h₀ := by
    intro h₀
    have e : g⁻¹ * (g * Formalism.MainNotions.S.blockW k r h₀ * g⁻¹) * g = Formalism.MainNotions.S.blockW k r h₀ := by
      simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hgd, Matrix.nonsing_inv_mul _ hgd,
        Matrix.mul_one]
    funext i j
    simp only [β, e, Formalism.MainNotions.S.blockW]
    simp
  have hβπ : ∀ h ∈ UWset k r z, β h ∈ Formalism.MainNotions.S.UJset (Formalism.MainNotions.S.allPos k) ∧
      π h = π (g * Formalism.MainNotions.S.blockW k r (β h) * g⁻¹) := by
    intro h hh
    obtain ⟨h₀, hh₀, rfl⟩ := TransportGeo.uw_eq_frame hT hg hh
    rw [hblk]
    exact ⟨hh₀, rfl⟩
  have hUWc := Transport.uw_closedSubgroup k r z
  have hNc := Transport.n_closedSubgroup k r
  set A : Set (Mt k r × Mt k r) := {p | Matrix.of p.1 ∈ UWset k r z ∧ Matrix.of p.2 ∈ Nset k r} with hA
  have hfst : Continuous (fun p : Mt k r × Mt k r => (Matrix.of p.1 : Mat k r)) := continuous_fst
  have hsnd : Continuous (fun p : Mt k r × Mt k r => (Matrix.of p.2 : Mat k r)) := continuous_snd
  have hAm : MeasurableSet A :=
    ((hUWc.closed.preimage hfst).inter (hNc.closed.preimage hsnd)).measurableSet
  have : SigmaFinite μW := hW.1
  have : SigmaFinite μN := hN.1
  have hWae : ∀ᵐ y ∂μW, Matrix.of y ∈ UWset k r z := by
    rw [ae_iff]; simpa using hW.2.2.1
  have hNae : ∀ᵐ y ∂μN, Matrix.of y ∈ Nset k r := by
    rw [ae_iff]; simpa using hN.2.2.1
  have hpae : ∀ᵐ p ∂(μW.prod μN), p ∈ A :=
    (Measure.quasiMeasurePreserving_fst.ae hWae).and (Measure.quasiMeasurePreserving_snd.ae hNae)
  rw [← Measure.restrict_eq_self_of_ae_mem hpae]
  refine ContinuousOn.aestronglyMeasurable ?_ hAm

  have h12 : Continuous (fun p : Mt k r × Mt k r => (Matrix.of p.1 : Mat k r) * Matrix.of p.2) :=
    hfst.matrix_mul hsnd
  have hm : Continuous (fun p : Mt k r × Mt k r =>
      P * (x₀⁻¹ * (Matrix.of p.1 * Matrix.of p.2 * x)) * P⁻¹) :=
    (continuous_const.matrix_mul (continuous_const.matrix_mul (h12.matrix_mul continuous_const))).matrix_mul
      continuous_const
  have hPs : ContinuousOn (fun p : Mt k r × Mt k r =>
      S7.PsiM T μ (P * (x₀⁻¹ * (Matrix.of p.1 * Matrix.of p.2 * x)) * P⁻¹)) A := by
    refine (S7.psiM_continuousOn T μ hμ).comp hm.continuousOn fun p hp => ?_
    have hs : Matrix.of p.1 * Matrix.of p.2 * x ∈ UH (Hpk k r) :=
      Transport.uh_mul (Transport.uh_mul hp.1.1 hp.2.1) hx
    exact (Transport.uh_facts hP (Transport.uh_mul (Transport.uh_facts hP hx₀).2.1 hs)).2.2
  have hf1 : ContinuousOn (fun p : Mt k r × Mt k r =>
      psiCoef T μ P v₁ v₂ (x₀⁻¹ * (Matrix.of p.1 * Matrix.of p.2 * x))) A := by
    unfold psiCoef
    exact continuousOn_const.inner (hPs.clm_apply continuousOn_const)

  have hψc : Continuous (Formalism.MainNotions.S.psiGen k r z c) := by
    unfold Formalism.MainNotions.S.psiGen
    refine Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (Complex.continuous_re.comp (continuous_finset_sum _ fun a _ => continuous_const.mul ?_))))
    by_cases hcond : a.val + 1 < r
    · simp only [Formalism.MainNotions.S.ellA, dif_pos hcond]
      exact (continuous_apply _).comp (continuous_apply _)
    · simp only [Formalism.MainNotions.S.ellA, dif_neg hcond]
      exact (continuous_apply (Formalism.QuantumDeterminants.eI k r a)).comp
        (continuous_id.matrix_mulVec (continuous_const (y := z)))
  have hinvc : ContinuousOn (fun p : Mt k r × Mt k r => (Matrix.of p.1 : Mat k r)⁻¹) A := by
    have hc : Continuous (fun p : Mt k r × Mt k r => Hpk k r * (Matrix.of p.1 : Mat k r)ᴴ * Hpk k r) :=
      (continuous_const.matrix_mul hfst.matrix_conjTranspose).matrix_mul continuous_const
    refine hc.continuousOn.congr fun p hp => ?_
    exact Matrix.inv_eq_left_inv (TransportGeo.uh_inv_eq hp.1.1)
  have hρc : ContinuousOn (fun h₀ => π (g * Formalism.MainNotions.S.blockW k r h₀ * g⁻¹) ξ)
      (Formalism.MainNotions.S.UJset (Formalism.MainNotions.S.allPos k)) := hρ.2.2.1.2.2 ξ
  have hf2' : ContinuousOn (fun p : Mt k r × Mt k r =>
      π (g * Formalism.MainNotions.S.blockW k r (β (Matrix.of p.1 : Mat k r)⁻¹) * g⁻¹) ξ) A :=
    hρc.comp (hβc.comp_continuousOn hinvc) fun p hp => (hβπ _ (hUWc.inv_mem _ hp.1)).1
  have hf2 : ContinuousOn (fun p : Mt k r × Mt k r =>
      chiInv (Formalism.MainNotions.S.psiGen k r z c) π (Matrix.of p.1) (Matrix.of p.2) ξ) A := by
    have e : Set.EqOn (fun p : Mt k r × Mt k r =>
        chiInv (Formalism.MainNotions.S.psiGen k r z c) π (Matrix.of p.1) (Matrix.of p.2) ξ)
        (fun p => star (Formalism.MainNotions.S.psiGen k r z c (Matrix.of p.2)) •
          π (g * Formalism.MainNotions.S.blockW k r (β (Matrix.of p.1 : Mat k r)⁻¹) * g⁻¹) ξ) A := by
      intro p hp
      simp only [chiInv]
      rw [(hβπ _ (hUWc.inv_mem _ hp.1)).2]
    refine ContinuousOn.congr ?_ e
    exact ((continuous_star.comp (hψc.comp hsnd)).continuousOn).smul hf2'
  exact hf1.smul hf2
end ReciprocityTheory.ChartRestriction.DS.Lap.TransportInt
