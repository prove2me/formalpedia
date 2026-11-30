-- Prove2me | solution 1 for Formalism.IndefR.Tow.SobPf.polyKernel_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:43:01.658039+00:00
-- url     : https://prove2.me/submissions/caf2e1f0-e919-4460-a428-c07988b867c9

import Definitions.hex_75.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfK
import Definitions.hex_92.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfAs
import Definitions.hex_7a.hex_40.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfKer
import Theorems.hex_1b.hex_c9.Thm_Formalism_IndefR_Tow_SobPf_evP_qP
import Theorems.hex_77.hex_f7.Thm_Formalism_IndefR_Tow_SobPf_continuous_qr
import Theorems.hex_fb.hex_b6.Thm_Formalism_IndefR_Tow_SobPf_qr_nonneg
import Theorems.hex_eb.hex_24.Thm_Formalism_IndefR_Tow_SobPf_qr_one
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f8.hex_78.Thm_Formalism_IndefR_Tow_SobPf_isCompact_KAt
import Theorems.hex_7b.hex_71.Thm_Formalism_IndefR_Tow_SobPf_one_mem_KAt
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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


section
noncomputable section
open Formalism.IndefR.Datum Matrix MeasureTheory Topology Filter
namespace Formalism.IndefR.Tow.SobPf
variable {n : ℕ}
private theorem norm_sub_one_sq_le_qr (k : Fin n → Fin n → ℂ) (a j : Fin n) :
    ‖k a j - (1 : Matrix (Fin n) (Fin n) ℂ) a j‖ ^ 2 ≤ qr k := by
  unfold qr
  exact le_trans (Finset.single_le_sum (f := fun j => ‖k a j - (1 : Matrix (Fin n) (Fin n) ℂ) a j‖ ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ j))
    (Finset.single_le_sum (f := fun a => ∑ j, ‖k a j - (1 : Matrix (Fin n) (Fin n) ℂ) a j‖ ^ 2)
      (fun a _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ a))
private theorem mem_ball_one_of_qr_lt_sq {r : ℝ} (hr : 0 < r) (k : Fin n → Fin n → ℂ) (h : qr k < r ^ 2) :
    k ∈ Metric.ball (Matrix.of.symm (1 : Matrix (Fin n) (Fin n) ℂ)) r := by
  rw [Metric.mem_ball, dist_pi_lt_iff hr]
  intro a
  rw [dist_pi_lt_iff hr]
  intro j
  rw [dist_eq_norm]
  show ‖k a j - (1 : Matrix (Fin n) (Fin n) ℂ) a j‖ < r
  have h1 := lt_of_le_of_lt (norm_sub_one_sq_le_qr k a j) h
  nlinarith [norm_nonneg (k a j - (1 : Matrix (Fin n) (Fin n) ℂ) a j)]
private theorem integrable_of_continuous_of_isHaarK {G s : Matrix (Fin n) (Fin n) ℂ} (hs : IsCartanInv G s)
    {μ : Measure (Fin n → Fin n → ℂ)} (hμ : IsHaarK G s μ) {f : (Fin n → Fin n → ℂ) → ℝ}
    (hf : Continuous f) : Integrable f μ := by
  haveI := hμ.1
  have hae : ∀ᵐ k ∂μ, k ∈ {k : Fin n → Fin n → ℂ | Matrix.of k ∈ KAt G s} := hμ.2.1
  have hK : IsCompact {k : Fin n → Fin n → ℂ | Matrix.of k ∈ KAt G s} := isCompact_KAt hs
  have h := hf.continuousOn.integrableOn_compact (μ := μ) hK
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hae] at h
end Formalism.IndefR.Tow.SobPf
end
end

set_option autoImplicit false
noncomputable section
open Formalism.IndefR.Datum Matrix MeasureTheory Topology Filter
open Formalism Formalism.IndefR Formalism.IndefR.Tow Formalism.IndefR.Tow.SobPf
variable {n : ℕ}
namespace Formalism.IndefR.Tow.SobPf
theorem _root_.solution : PolyKernel := by
  intro n G s hs μ hμ U hU η hη
  haveI := hμ.1
  have hKae : ∀ᵐ k ∂μ, Matrix.of k ∈ KAt G s := hμ.2.1
  have hK : IsCompact {k : Fin n → Fin n → ℂ | Matrix.of k ∈ KAt G s} := isCompact_KAt hs
  obtain ⟨M, hM⟩ := hK.bddAbove_image (continuous_qr (n := n)).continuousOn
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = max M 0 + 1 := ⟨_, rfl⟩
  have hMR : M < R := by rw [hRdef]; linarith [le_max_left M 0]
  have hRpos : 0 < R := by rw [hRdef]; linarith [le_max_right M 0]
  have hRinv : 0 < R⁻¹ := inv_pos.2 hRpos
  have hbK : ∀ k : Fin n → Fin n → ℂ, Matrix.of k ∈ KAt G s →
      0 ≤ 1 - R⁻¹ * qr k ∧ 1 - R⁻¹ * qr k ≤ 1 := by
    intro k hk
    have h0 : qr k ≤ M := hM (Set.mem_image_of_mem qr
      (show k ∈ {k : Fin n → Fin n → ℂ | Matrix.of k ∈ KAt G s} from hk))
    have h2 : R⁻¹ * qr k ≤ 1 := by
      calc R⁻¹ * qr k ≤ R⁻¹ * R := mul_le_mul_of_nonneg_left (by linarith) hRinv.le
        _ = 1 := inv_mul_cancel₀ hRpos.ne'
    have h3 : 0 ≤ R⁻¹ * qr k := mul_nonneg hRinv.le (qr_nonneg k)
    constructor <;> linarith
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = min (r ^ 2) R := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεdef]; exact lt_min (pow_pos hr 2) hRpos
  have hεr : ε ≤ r ^ 2 := by rw [hεdef]; exact min_le_left _ _
  have hεR : R⁻¹ * ε ≤ 1 := by
    calc R⁻¹ * ε ≤ R⁻¹ * R := mul_le_mul_of_nonneg_left (by rw [hεdef]; exact min_le_right _ _) hRinv.le
      _ = 1 := inv_mul_cancel₀ hRpos.ne'
  obtain ⟨β, hβdef⟩ : ∃ β : ℝ, β = 1 - R⁻¹ * ε := ⟨_, rfl⟩
  obtain ⟨α, hαdef⟩ : ∃ α : ℝ, α = 1 - R⁻¹ * (ε / 2) := ⟨_, rfl⟩
  have hβ0 : 0 ≤ β := by rw [hβdef]; linarith
  have hαβ : β < α := by rw [hβdef, hαdef]; nlinarith [mul_pos hRinv hε]
  have hα0 : 0 < α := by rw [hαdef]; nlinarith [mul_pos hRinv hε]
  have hbW : ∀ k : Fin n → Fin n → ℂ, ε ≤ qr k → 1 - R⁻¹ * qr k ≤ β := by
    intro k hk
    have := mul_le_mul_of_nonneg_left hk hRinv.le
    rw [hβdef]; linarith
  have hbV : ∀ k : Fin n → Fin n → ℂ, qr k < ε / 2 → α ≤ 1 - R⁻¹ * qr k := by
    intro k hk
    have := mul_le_mul_of_nonneg_left hk.le hRinv.le
    rw [hαdef]; linarith
  have hVmeas : MeasurableSet {k : Fin n → Fin n → ℂ | qr k < ε / 2} :=
    measurableSet_lt (continuous_qr (n := n)).measurable measurable_const
  have hμV : 0 < μ {k : Fin n → Fin n → ℂ | qr k < ε / 2} := by
    refine hμ.2.2.2 _ (isOpen_lt continuous_qr continuous_const) ⟨Matrix.of.symm 1, ?_, ?_⟩
    · show qr (Matrix.of.symm (1 : Matrix (Fin n) (Fin n) ℂ)) < ε / 2
      rw [qr_one]; positivity
    · exact one_mem_KAt G s
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ, m = (μ {k : Fin n → Fin n → ℂ | qr k < ε / 2}).toReal := ⟨_, rfl⟩
  have hm : 0 < m := by rw [hmdef]; exact ENNReal.toReal_pos hμV.ne' (measure_ne_top μ _)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (mul_pos hη hm) ((div_lt_one hα0).2 hαβ)
  obtain ⟨g, hgdef⟩ : ∃ g : (Fin n → Fin n → ℂ) → ℝ, g = fun k => (1 - R⁻¹ * qr k) ^ N := ⟨_, rfl⟩
  have hgk : ∀ k, g k = (1 - R⁻¹ * qr k) ^ N := fun k => by rw [hgdef]
  have hg_cont : Continuous g := by
    rw [hgdef]; exact (continuous_const.sub (continuous_const.mul continuous_qr)).pow N
  have hg_int : Integrable g μ := integrable_of_continuous_of_isHaarK hs hμ hg_cont
  have hg_nn : ∀ᵐ k ∂μ, 0 ≤ g k := hKae.mono fun k hk => by rw [hgk]; exact pow_nonneg (hbK k hk).1 N
  obtain ⟨I, hIdef⟩ : ∃ I : ℝ, I = ∫ k, g k ∂μ := ⟨_, rfl⟩
  have hI : α ^ N * m ≤ I := by
    have h1 : α ^ N * m ≤ ∫ k in {k : Fin n → Fin n → ℂ | qr k < ε / 2}, g k ∂μ := by
      rw [hmdef]
      have h := setIntegral_ge_of_const_le hVmeas (measure_ne_top μ _)
        (fun k (hk : k ∈ {k : Fin n → Fin n → ℂ | qr k < ε / 2}) =>
          (show α ^ N ≤ g k by rw [hgk]; exact pow_le_pow_left₀ hα0.le (hbV k hk) N))
        hg_int.integrableOn
      refine le_trans (le_of_eq ?_) h
      first
        | rfl
        | exact mul_comm _ _
        | ring1
        | (simp only [Measure.real]; ring1)
        | (simp [Measure.real, mul_comm]; done)
    have h2 : ∫ k in {k : Fin n → Fin n → ℂ | qr k < ε / 2}, g k ∂μ ≤ ∫ k, g k ∂μ :=
      setIntegral_le_integral hg_int hg_nn
    rw [hIdef]; linarith
  have hIpos : 0 < I := lt_of_lt_of_le (mul_pos (pow_pos hα0 N) hm) hI
  have hcm : ∫ k, I⁻¹ * g k ∂μ = I⁻¹ * ∫ k, g k ∂μ := by
    first
      | exact integral_const_mul I⁻¹ _
      | exact integral_mul_left I⁻¹ _
  have hnr : ∀ x : ℝ, 0 ≤ x → ‖(x : ℂ)‖ = x := fun x hx => by
    first
      | exact Complex.norm_of_nonneg hx
      | (rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx])
      | simp [abs_of_nonneg hx]
  obtain ⟨q, hqdef⟩ : ∃ q : MvPolynomial ((Fin n × Fin n) ⊕ (Fin n × Fin n)) ℂ,
      q = MvPolynomial.C ((I⁻¹ : ℝ) : ℂ) *
        (MvPolynomial.C 1 - MvPolynomial.C ((R⁻¹ : ℝ) : ℂ) * qP) ^ N := ⟨_, rfl⟩
  have hF : ∀ k, evP q k = ((I⁻¹ * g k : ℝ) : ℂ) := by
    intro k
    have hq := evP_qP k
    simp only [evP] at hq ⊢
    rw [hqdef, hgk]
    simp only [map_mul, map_pow, map_sub, MvPolynomial.eval_C, hq]
    push_cast
    ring
  have hgI : Integrable (fun k => ((I⁻¹ * g k : ℝ) : ℂ)) μ := (hg_int.const_mul I⁻¹).ofReal
  refine ⟨q, ?_, ?_, ?_, ?_⟩
  · rw [show evP q = fun k => ((I⁻¹ * g k : ℝ) : ℂ) from funext hF]
    exact hgI
  · simp only [hF]
    have hc : ∫ k, ((I⁻¹ * g k : ℝ) : ℂ) ∂μ = ((∫ k, I⁻¹ * g k ∂μ : ℝ) : ℂ) := by
      first
        | exact integral_complex_ofReal
        | exact integral_ofReal
        | exact (integral_ofReal (𝕜 := ℂ))
    rw [hc, hcm, ← hIdef, inv_mul_cancel₀ hIpos.ne', Complex.ofReal_one]
  · simp only [hF]
    have hae : (fun k => ‖((I⁻¹ * g k : ℝ) : ℂ)‖) =ᵐ[μ] fun k => I⁻¹ * g k := by
      filter_upwards [hg_nn] with k hk
      exact hnr _ (mul_nonneg (inv_nonneg.2 hIpos.le) hk)
    rw [integral_congr_ae hae, hcm, ← hIdef, inv_mul_cancel₀ hIpos.ne']
  · simp only [hF]
    have hWU : {k : Fin n → Fin n → ℂ | qr k < ε} ⊆ U := fun k hk =>
      hball (mem_ball_one_of_qr_lt_sq hr k (lt_of_lt_of_le hk hεr))
    have hWc : MeasurableSet {k : Fin n → Fin n → ℂ | qr k < ε}ᶜ :=
      (measurableSet_lt (continuous_qr (n := n)).measurable measurable_const).compl
    have hni : Integrable (fun k => ‖((I⁻¹ * g k : ℝ) : ℂ)‖) μ := hgI.norm
    have step1 : ∫ k in Uᶜ, ‖((I⁻¹ * g k : ℝ) : ℂ)‖ ∂μ ≤
        ∫ k in {k : Fin n → Fin n → ℂ | qr k < ε}ᶜ, ‖((I⁻¹ * g k : ℝ) : ℂ)‖ ∂μ :=
      setIntegral_mono_set hni.integrableOn (ae_of_all _ fun k => norm_nonneg _)
        (Set.compl_subset_compl.2 hWU).eventuallyLE
    have step2 : ∫ k in {k : Fin n → Fin n → ℂ | qr k < ε}ᶜ, ‖((I⁻¹ * g k : ℝ) : ℂ)‖ ∂μ ≤
        ∫ k in {k : Fin n → Fin n → ℂ | qr k < ε}ᶜ, I⁻¹ * β ^ N ∂μ := by
      refine setIntegral_mono_ae_restrict hni.integrableOn (integrable_const _).integrableOn ?_
      rw [Filter.EventuallyLE, ae_restrict_iff' hWc]
      filter_upwards [hKae] with k hkK hkW
      have hkW' : ε ≤ qr k := by
        by_contra hc
        exact hkW (not_le.1 hc)
      have hb := hbK k hkK
      rw [hnr _ (mul_nonneg (inv_nonneg.2 hIpos.le) (by rw [hgk]; exact pow_nonneg hb.1 N)), hgk]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.1 (hbW k hkW') N) (inv_nonneg.2 hIpos.le)
    have step3 : ∫ k in {k : Fin n → Fin n → ℂ | qr k < ε}ᶜ, I⁻¹ * β ^ N ∂μ ≤ I⁻¹ * β ^ N := by
      rw [setIntegral_const, smul_eq_mul]
      refine mul_le_of_le_one_left (mul_nonneg (inv_nonneg.2 hIpos.le) (pow_nonneg hβ0 N)) ?_
      first
        | exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
        | exact measureReal_le_one
        | simp
    have hβN : β ^ N = (β / α) ^ N * α ^ N := by
      rw [div_pow, div_mul_cancel₀ _ (pow_pos hα0 N).ne']
    have h4 : β ^ N < η * I := by
      calc β ^ N = (β / α) ^ N * α ^ N := hβN
        _ < (η * m) * α ^ N := mul_lt_mul_of_pos_right hN (pow_pos hα0 N)
        _ = η * (α ^ N * m) := by ring
        _ ≤ η * I := mul_le_mul_of_nonneg_left hI hη.le
    have step4 : I⁻¹ * β ^ N < η := by
      calc I⁻¹ * β ^ N < I⁻¹ * (η * I) := mul_lt_mul_of_pos_left h4 (inv_pos.2 hIpos)
        _ = η := by rw [mul_comm η, ← mul_assoc, inv_mul_cancel₀ hIpos.ne', one_mul]
    linarith
end Formalism.IndefR.Tow.SobPf
