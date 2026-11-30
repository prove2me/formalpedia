-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OdeRoots.Above.odeB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T16:01:16.173087+00:00
-- url     : https://prove2.me/submissions/e61d8b04-89e4-4e59-a773-20bc85e56c00

import Mathlib
import Definitions.hex_0f.hex_bf.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_LineFormulas_RightRule
import Definitions.hex_e3.hex_36.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_NilpotentOdeSecond
import Theorems.hex_ec.hex_90.Thm_GlobalTheory_CompanionTheory_OdeRoots_Above_energy_lower
import Theorems.hex_78.hex_67.Thm_GlobalTheory_CompanionTheory_OdeRoots_Above_exists_small_of_lintegral
import Theorems.hex_e0.hex_b0.Thm_GlobalTheory_CompanionTheory_OdeRoots_Above_young_tail
import Theorems.hex_f3.hex_90.Thm_CompanionTheory_D_DSIC_lift_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_0b.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qh27_smooth_on_group_sum__6121d826b00c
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
attribute [local simp] CompanionTheory.D.DSIC.lift_apply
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
open MeasureTheory Set Filter
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OdeRoots GlobalTheory.CompanionTheory.OdeRoots.Above
namespace GlobalTheory.CompanionTheory.OdeRoots.Above
theorem _root_.solution : CompanionTheory.RgExh.Dec.N.OdeB := by
  intro z s s' hs hs' f g hf hg hgi hfi
  obtain ⟨a, hadef⟩ : ∃ a : ℝ, a = z.re - s := ⟨_, rfl⟩
  have ha : 0 < a := by rw [hadef]; exact sub_pos.2 hs

  let ft : ℝ → ℂ := fun t => f (max t 0)
  have hfon : ContinuousOn f (Ici 0) := fun t ht =>
    (hf t ht).continuousAt.continuousWithinAt
  have hft : Continuous ft :=
    hfon.comp_continuous (continuous_id.max continuous_const) (fun t => mem_Ici.2 (le_max_right _ _))
  have hfe : ∀ t, 0 ≤ t → ft t = f t := fun t ht => by simp [ft, max_eq_left ht]
  let E : ℝ → ℝ := fun t => Real.exp (-2 * s * t)
  have hE : Continuous E := by fun_prop
  have hEpos : ∀ t, 0 ≤ E t := fun t => (Real.exp_pos _).le
  let U : ℝ → ℝ := fun t => ‖ft t‖ ^ 2 * E t
  let V : ℝ → ℝ := fun t => ‖g t‖ ^ 2 * E t
  have hU : Continuous U := by fun_prop
  have hV : Continuous V := by fun_prop
  have hUn : ∀ t, 0 ≤ U t := fun t => mul_nonneg (by positivity) (hEpos t)
  have hVn : ∀ t, 0 ≤ V t := fun t => mul_nonneg (by positivity) (hEpos t)
  let D : ℝ → ℝ := fun t =>
    2 * (inner ℝ (ft t) (z * ft t + g t)) * E t + ‖ft t‖ ^ 2 * (E t * (-2 * s))
  have hD : Continuous D := by
    have : Continuous fun t => inner ℝ (ft t) (z * ft t + g t) :=
      Continuous.inner hft (by fun_prop)
    fun_prop
  have hDge : ∀ t, a * U t - (1 / a) * V t ≤ D t := fun t => by
    have := energy_lower z (ft t) (g t) s a (E t) ha (hEpos t)
    rw [← hadef] at this
    have e : 2 * a - a = a := by ring
    rw [e] at this
    exact this
  have hderiv : ∀ t, 0 ≤ t → HasDerivAt (fun x => ‖f x‖ ^ 2 * E x) (D t) t := by
    intro t ht
    have h1 := (hf t ht).norm_sq
    have h2 : HasDerivAt E (E t * (-2 * s)) t := by
      have := ((hasDerivAt_id t).const_mul (-2 * s)).exp
      simpa [E] using this
    have e : D t = 2 * (inner ℝ (f t) (z * f t + g t)) * E t + ‖f t‖ ^ 2 * (E t * (-2 * s)) := by
      simp only [D, hfe t ht]
    rw [e]
    exact h1.mul h2

  have hVlin : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (V t)) < ⊤ := by
    refine lt_of_le_of_lt (le_of_eq ?_) hgi
    refine lintegral_congr fun t => ?_
    simp only [V, E]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm_eq_enorm]
  have hVint : IntegrableOn V (Ioi 0) :=
    ⟨hV.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ hVn)).2 hVlin⟩
  set C : ℝ := ∫ t in Ioi (0 : ℝ), V t with hC
  have hVle : ∀ t T, 0 ≤ t → t ≤ T → ∫ r in t..T, V r ≤ C := by
    intro t T ht hT
    rw [intervalIntegral.integral_of_le hT]
    exact setIntegral_mono_set hVint (ae_of_all _ hVn)
      (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ht)).eventuallyLE

  have hWlin : (∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal (‖f t‖ ^ 2 * Real.exp (-2 * s' * t))) < ⊤ := by
    refine lt_of_le_of_lt (le_of_eq ?_) hfi
    refine lintegral_congr fun t => ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm_eq_enorm]

  let Fz : ℝ → ℂ := fun r => Complex.exp (-z * r) * f r
  let Fd : ℝ → ℂ := fun r => Complex.exp (-z * r) * g r
  have hFdc : Continuous Fd := by fun_prop
  have hFd : ∀ r, 0 ≤ r → HasDerivAt Fz (Fd r) r := by
    intro r hr
    have h0 : HasDerivAt (fun r : ℝ => -z * (r : ℂ)) (-z) r := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).const_mul (-z)
    have h1 := h0.cexp.mul (hf r hr)
    refine h1.congr_deriv ?_
    simp only [Fd]
    ring
  have hnexp : ∀ r : ℝ, ‖Complex.exp (-z * r)‖ = Real.exp (-z.re * r) := by
    intro r
    rw [Complex.norm_exp]
    simp
  let x : ℝ → ℝ := fun r => ‖g r‖ * Real.exp (-s * r)
  have hxc : Continuous x := by fun_prop
  have hx2 : ∀ r, x r ^ 2 = V r := by
    intro r
    simp only [x, V, E]
    rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
    congr 2
    ring
  have hFdn : ∀ r, ‖Fd r‖ = Real.exp (-a * r) * x r := by
    intro r
    simp only [Fd, x]
    rw [norm_mul, hnexp]
    have e : Real.exp (-z.re * r) = Real.exp (-a * r) * Real.exp (-s * r) := by
      rw [← Real.exp_add, hadef]
      congr 1
      ring
    rw [e]
    ring
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = C / 2 + 1 / (4 * a) := ⟨_, rfl⟩

  have hUb : ∀ t, 0 ≤ t → ‖f t‖ * Real.exp (-s * t) ≤ K := by
    intro t ht
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hpos : 0 < (ε * Real.exp (-a * t)) ^ 2 := by positivity
    obtain ⟨T, hT, hTW⟩ := exists_small_of_lintegral _ hWlin t ht _ hpos
    have hT0 : 0 ≤ T := ht.trans hT
    have hFT : ‖Fz T‖ ≤ ε * Real.exp (-a * t) := by
      have h1 : ‖Fz T‖ ^ 2 ≤ ‖f T‖ ^ 2 * Real.exp (-2 * s' * T) := by
        simp only [Fz]
        rw [norm_mul, hnexp, mul_pow, sq (Real.exp _), ← Real.exp_add, mul_comm]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        nlinarith [mul_nonneg (sub_nonneg.2 hs') hT0]
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1
        (h1.trans hTW.le)
    have hdiff : ‖Fz t‖ ≤ ‖Fz T‖ + ∫ r in t..T, ‖Fd r‖ := by
      have hI : ∫ r in t..T, Fd r = Fz T - Fz t := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr => ?_)
          (hFdc.intervalIntegrable _ _)
        rw [uIcc_of_le hT] at hr
        exact hFd r (ht.trans hr.1)
      have hn := intervalIntegral.norm_integral_le_integral_norm (f := Fd) (μ := volume) hT
      rw [hI] at hn
      have h2 := norm_sub_norm_le (Fz t) (Fz T)
      rw [norm_sub_rev] at h2
      linarith
    have hint : ∫ r in t..T, ‖Fd r‖ ≤ Real.exp (-a * t) * K := by
      have h3 := young_tail a C ha x hxc t T hT (by
        simp only [hx2]
        exact hVle t T ht hT)
      simp only [hFdn]
      rw [hK]
      exact h3
    have hFt : ‖Fz t‖ * Real.exp (a * t) = ‖f t‖ * Real.exp (-s * t) := by
      simp only [Fz]
      rw [norm_mul, hnexp]
      have e : Real.exp (-s * t) = Real.exp (-z.re * t) * Real.exp (a * t) := by
        rw [← Real.exp_add, hadef]
        congr 1
        ring
      rw [e]
      ring
    have hcan : Real.exp (-a * t) * Real.exp (a * t) = 1 := by
      rw [← Real.exp_add]
      simp
    have h4 : ‖Fz t‖ ≤ (ε + K) * Real.exp (-a * t) := by linarith
    have h5 := mul_le_mul_of_nonneg_right h4 (Real.exp_pos (a * t)).le
    rw [hFt, mul_assoc, hcan, mul_one] at h5
    linarith

  have hCn : 0 ≤ C := setIntegral_nonneg measurableSet_Ioi fun t _ => hVn t
  have hbound : ∀ T, 0 ≤ T → ∫ t in (0 : ℝ)..T, U t ≤ (K ^ 2 + (1 / a) * C) / a := by
    intro T hT
    have hI : ∫ t in (0 : ℝ)..T, D t = ‖f T‖ ^ 2 * E T - ‖f 0‖ ^ 2 * E 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x => ‖f x‖ ^ 2 * E x) (fun t ht => ?_) (hD.intervalIntegrable _ _)
      rw [uIcc_of_le hT] at ht
      exact hderiv t ht.1
    have hmono : ∫ t in (0 : ℝ)..T, (a * U t - (1 / a) * V t) ≤ ∫ t in (0 : ℝ)..T, D t :=
      intervalIntegral.integral_mono_on hT
        (((continuous_const.mul hU).sub (continuous_const.mul hV)).intervalIntegrable _ _)
        (hD.intervalIntegrable _ _) (fun t _ => hDge t)
    have hsplit : ∫ t in (0 : ℝ)..T, (a * U t - (1 / a) * V t) =
        a * (∫ t in (0 : ℝ)..T, U t) - (1 / a) * ∫ t in (0 : ℝ)..T, V t := by
      have c1 : IntervalIntegrable (fun t => a * U t) volume 0 T :=
        (continuous_const.mul hU).intervalIntegrable _ _
      have c2 : IntervalIntegrable (fun t => (1 / a) * V t) volume 0 T :=
        (continuous_const.mul hV).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub c1 c2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hUT : ‖f T‖ ^ 2 * E T ≤ K ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) (hUb T hT) 2
      have e : (‖f T‖ * Real.exp (-s * T)) ^ 2 = ‖f T‖ ^ 2 * E T := by
        simp only [E]
        rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
        congr 2
        ring
      rwa [e] at h1
    have h0 : 0 ≤ ‖f 0‖ ^ 2 * E 0 := mul_nonneg (by positivity) (hEpos 0)
    have hVa : (1 / a) * ∫ t in (0 : ℝ)..T, V t ≤ (1 / a) * C :=
      mul_le_mul_of_nonneg_left (hVle 0 T le_rfl hT) (by positivity)
    rw [le_div_iff₀ ha]
    rw [hI, hsplit] at hmono
    nlinarith
  have hUint : IntegrableOn U (Ioi 0) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded
      ((K ^ 2 + (1 / a) * C) / a) 0 (l := atTop) (b := fun T : ℝ => T)
      (fun T => (hU.integrableOn_Icc (a := 0) (b := T)).mono_set Ioc_subset_Icc_self) tendsto_id ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hUn _)] using hbound T hT
  have hfin := hUint.lintegral_lt_top
  refine lt_of_le_of_lt (le_of_eq ?_) hfin
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : (0 : ℝ) ≤ t := le_of_lt ht
  simp only [U, E, hfe t ht0]
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _),
    ofReal_norm_eq_enorm]
end GlobalTheory.CompanionTheory.OdeRoots.Above
