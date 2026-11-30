-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMeasure_proof_641769f70f4d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:41:49.778989+00:00
-- url     : https://prove2.me/submissions/efdafc8f-97de-4b35-9a95-794d2e369af4

import Mathlib
import Definitions.hex_fb.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerBlockMeasure
import Definitions.hex_5f.hex_38.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerBlockPointNorm
import Definitions.hex_0e.hex_dd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerBlockOldPartSurj
import Definitions.hex_13.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPrimeZariskiDense
import Definitions.hex_7b.hex_8e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPowerBlockMeasure
import Theorems.hex_ef.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMeasure_measurableSet_mcPts_e7ade3797bd2
import Theorems.hex_2c.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMeasure_eval_smul_homogC_37a93c12e628
import Theorems.hex_5b.hex_95.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMeasure_isMultiHomog_map_9ae60fe682ef
import Theorems.hex_4b.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMeasure_continuous_conjPt__6be5db356717
import Theorems.hex_06.hex_70.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMeasure_conjPt_mem_3bbc054f83a4
import Theorems.hex_be.hex_09.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMeasure_sameOrbit_conj_96803ed2515d
import Theorems.hex_1c.hex_53.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMeasure_measurable_oldPart_736bb1faa261
import Theorems.hex_af.hex_72.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMeasure_continuous_oldPart_0d1c9cd95861
import Theorems.hex_a2.hex_36.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMeasure_oldPart_mem_a69a81290ad7
import Theorems.hex_a8.hex_16.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMeasure_eval_oldPart_orbit_573fa95cb6d5
import Theorems.hex_0a.hex_33.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMeasure_continuousOn_lift_c0d3c021993a
import Theorems.hex_1a.hex_32.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMeasure_continuous_orbitFun_ae7173eec863
import Theorems.hex_6d.hex_96.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMeasure_exists_measurable_lift_735aa3158600
import Theorems.hex_42.hex_1f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMeasure_dV_pos_of_isOpen_fa159993cc39
import Theorems.hex_b7.hex_fe.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMeasure_aesm_map_f150b5900991
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory
open scoped ENNReal
noncomputable section
set_option linter.unusedSectionVars false
open PowerBlockMeasure
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace PowerBlockMeasure
theorem _root_.solution (hPN : PowerBlockPointNorm.Statement) (hOS : PowerBlockOldPartSurj.Statement)
    (hZD : PrimeZariskiDense.Statement) : PowerBlockMeasure.Statement := by
  intro K _ _ ι _ Ω _ y A m N D v B J R _ _ dV hA hB hBa hV hv hgen hrel
  classical
  have := hV.1
  obtain ⟨φ, hφm, hφ⟩ := exists_measurable_lift R
  have hφP : ∀ x, φ x ∈ mcPts (mCoordIdeal (addBlock y v)) := fun x => by
    obtain ⟨x₀, hx, he⟩ := hφ x
    rw [he]
    exact R.mem x₀ x hx
  have hφO : ∀ x, SameOrbit (φ x) (R.lift x x) := fun x => by
    obtain ⟨x₀, hx, he⟩ := hφ x
    rw [he]
    exact R.compat x₀ x x ⟨hx, R.mem_U x⟩
  set ψ : R.X → (Σ k, ι k) → ℂ := fun x => basePart₂ (φ x) with hψdef
  have hψm : Measurable ψ := measurable_oldPart.comp hφm
  have hcm : Measurable (conjPt ∘ ψ) := continuous_conjPt'.measurable.comp hψm
  have hψP : ∀ x, ψ x ∈ mcPts (mCoordIdeal y) := fun x => oldPart_mem (hφP x)
  have hcP : ∀ x, (conjPt ∘ ψ) x ∈ mcPts (mCoordIdeal y) := fun x => conjPt_mem (hψP x)
  have hT := measurableSet_mcPts (mCoordIdeal y)
  refine ⟨(2⁻¹ : ℝ≥0∞) • (dV.map ψ + dV.map (conjPt ∘ ψ)), ?_, ?_, ?_, ?_⟩
  ·
    constructor
    rw [Measure.smul_apply, Measure.add_apply, Measure.map_apply hψm MeasurableSet.univ,
      Measure.map_apply hcm MeasurableSet.univ, Set.preimage_univ, Set.preimage_univ, measure_univ, smul_eq_mul,
      one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
  ·
    rw [Measure.smul_apply, Measure.add_apply, Measure.map_apply hψm hT.compl, Measure.map_apply hcm hT.compl]
    have h1 : ψ ⁻¹' (mcPts (mCoordIdeal y))ᶜ = ∅ := by
      ext x
      simp [hψP x]
    have h2 : (conjPt ∘ ψ) ⁻¹' (mcPts (mCoordIdeal y))ᶜ = ∅ := by
      ext x
      simpa using hcP x
    rw [h1, h2, measure_empty, add_zero, smul_zero]
  ·
    intro d f hf hae

    have h1 : dV {x | ¬ eval (ψ x) f = 0} = 0 := by
      have hS0 := ae_iff.1 hae
      rw [Measure.smul_apply, Measure.add_apply, smul_eq_mul, mul_eq_zero, add_eq_zero] at hS0
      have hS1 : dV.map ψ {z | ¬ eval z f = 0} = 0 := by
        rcases hS0 with h | h
        · exact absurd h (by simp)
        · exact h.1
      exact ae_iff.1 (ae_of_ae_map hψm.aemeasurable (ae_iff.2 hS1))

    have h2 : ∀ x, eval (basePart₂ (R.lift x x)) f = 0 := by
      set S := {x | eval (basePart₂ (R.lift x x)) f ≠ 0} with hSdef
      have hSo : IsOpen S := by
        rw [isOpen_iff_mem_nhds]
        intro x₀ hx₀
        have hU := (R.isOpen_U x₀).mem_nhds (R.mem_U x₀)
        have hc : ContinuousAt (fun x => eval (basePart₂ (R.lift x₀ x)) f) x₀ :=
          (continuous_eval f).continuousAt.comp
            (continuous_oldPart.continuousAt.comp ((continuousOn_lift R x₀).continuousAt hU))
        obtain ⟨u, hu, hue⟩ := eval_oldPart_orbit hf (R.compat x₀ x₀ x₀ ⟨R.mem_U x₀, R.mem_U x₀⟩)
        have hne : eval (basePart₂ (R.lift x₀ x₀)) f ≠ 0 := by
          rw [hue]
          exact mul_ne_zero hu hx₀
        filter_upwards [hU, hc.eventually_ne hne] with x hx hx'
        obtain ⟨u', hu', hue'⟩ := eval_oldPart_orbit hf (R.compat x₀ x x ⟨hx, R.mem_U x⟩)
        intro h0
        apply hx'
        rw [hue', h0, mul_zero]
      have hSnull : dV S = 0 := by
        refine measure_mono_null (fun x hx => ?_) h1
        obtain ⟨u, hu, hue⟩ := eval_oldPart_orbit hf (hφO x)
        intro h0
        apply hx
        have : u * eval (basePart₂ (R.lift x x)) f = 0 := by rw [← hue]; exact h0
        exact (mul_eq_zero.1 this).resolve_left hu
      intro x
      by_contra hx
      exact (dV_pos_of_isOpen R hV hSo ⟨x, hx⟩).ne' hSnull

    have h3 : ∀ z ∈ mcPts (mCoordIdeal (addBlock y v)), z ∉ mcPts J → eval (basePart₂ z) f = 0 := by
      intro z hz hzJ
      obtain ⟨x, hx⟩ := R.surj z hz hzJ
      obtain ⟨u, hu, hue⟩ := eval_oldPart_orbit hf hx
      have := h2 x
      rw [hue] at this
      exact (mul_eq_zero.1 this).resolve_left hu

    have hprime : (mCoordIdeal (addBlock y v)).IsPrime := RingHom.ker_isPrime _
    obtain ⟨j, hjJ, hjP⟩ := SetLike.not_le_iff_exists.1 R.nondeg
    have h4 : ∀ z ∈ mcPts (mCoordIdeal (addBlock y v)), eval (basePart₂ z) f = 0 := by
      intro z hz
      have := hZD (Option K) (addIdx ι N) (mCoordIdeal (addBlock y v)) j hprime hjP
        (rename (oldV (ι := ι) (N := N)) f) (fun z' hz' hj => ?_) z hz
      · rwa [eval_rename] at this
      · rw [eval_rename]
        exact h3 z' hz' fun hzJ => hj (hzJ.2 j hjJ)

    intro x hx
    obtain ⟨z, hz, rfl⟩ := hOS K ι Ω y A.a m N v hv hgen x hx
    exact h4 z hz
  ·
    intro q F hF
    obtain ⟨hcont, hpt⟩ := hPN K ι Ω y A m N v B hA.continuousOn hBa hv hrel q F hF
    have hFC := isMultiHomog_map hF
    set Φ : ((Σ k, addIdx ι N k) → ℂ) → ℝ :=
      fun z => (‖eval z (map (Int.castRingHom ℂ) F)‖ / B.h z ^ q) ^ 2 with hΦdef
    have hΦinv : ∀ z z', SameOrbit z z' → Φ z = Φ z' := by
      rintro _ z' ⟨c, hc, rfl⟩
      have hF' : eval (fun p => c p.1 * z' p) (map (Int.castRingHom ℂ) F) =
          c none ^ q * eval z' (map (Int.castRingHom ℂ) F) := by
        rw [eval_smul_homogC _ _ hFC c z', Finset.prod_eq_single (none : Option K)]
        · simp [blockDeg]
        · intro k _ hk
          simp [blockDeg, hk]
        · simp
      have hB' : B.h (fun p => c p.1 * z' p) = ‖c none‖ * B.h z' := by
        rw [B.smul c z' hc, hBa, Finset.prod_eq_single (none : Option K)]
        · simp [unitDeg]
        · intro k _ hk
          simp [unitDeg, hk]
        · simp
      have hcn : ‖c none‖ ^ q ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 (hc none))
      simp only [hΦdef, hF', hB', norm_mul, norm_pow, mul_pow]
      rw [mul_div_mul_left _ _ hcn]
    have hΦc : ContinuousOn Φ {z | ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0} := by
      refine ContinuousOn.pow (ContinuousOn.div (continuous_eval _).norm.continuousOn
        (hB.continuousOn.pow q) fun z hz => pow_ne_zero _ (B.pos z hz).ne') 2
    have hc1 : Continuous fun x => Φ (R.lift x x) := continuous_orbitFun R hΦc hΦinv
    have hc2 : Continuous fun x => Φ (conjPt (R.lift x x)) := by
      refine continuous_orbitFun R (g := fun z => Φ (conjPt z))
        (hΦc.comp continuous_conjPt'.continuousOn fun z hz k => ?_) fun z z' h => hΦinv _ _ (sameOrbit_conj h)
      obtain ⟨i, hi⟩ := hz k
      exact ⟨i, by simpa [conjPt] using hi⟩
    set s := aeval (addBlock y v) F
    set g : ((Σ k, ι k) → ℂ) → ℝ := fun x => secNormAt y A (m * q) s x ^ 2 with hgdef
    have hg1 : ∀ x, g (ψ x) = Φ (R.lift x x) := fun x => by
      simp only [hgdef, hψdef]
      rw [hpt _ (hφP x)]
      exact hΦinv _ _ (hφO x)
    have hg2 : ∀ x, g ((conjPt ∘ ψ) x) = Φ (conjPt (R.lift x x)) := fun x => by
      have e : (conjPt ∘ ψ) x = basePart₂ (conjPt (φ x)) := rfl
      simp only [hgdef]
      rw [e, hpt _ (conjPt_mem (hφP x))]
      exact hΦinv _ _ (sameOrbit_conj (hφO x))
    have hgc : ContinuousOn g (mcPts (mCoordIdeal y)) := hcont.pow 2
    have hgm1 : AEStronglyMeasurable g (dV.map ψ) := aesm_map hψm hT hψP hgc
    have hgm2 : AEStronglyMeasurable g (dV.map (conjPt ∘ ψ)) := aesm_map hcm hT hcP hgc
    have hi1 : Integrable (fun x => Φ (R.lift x x)) dV :=
      integrableOn_univ.1 (hc1.continuousOn.integrableOn_compact isCompact_univ)
    have hi2 : Integrable (fun x => Φ (conjPt (R.lift x x))) dV :=
      integrableOn_univ.1 (hc2.continuousOn.integrableOn_compact isCompact_univ)
    have hI1 : Integrable g (dV.map ψ) := by
      rw [integrable_map_measure hgm1 hψm.aemeasurable]
      have : g ∘ ψ = fun x => Φ (R.lift x x) := funext hg1
      rw [this]
      exact hi1
    have hI2 : Integrable g (dV.map (conjPt ∘ ψ)) := by
      rw [integrable_map_measure hgm2 hcm.aemeasurable]
      have : g ∘ (conjPt ∘ ψ) = fun x => Φ (conjPt (R.lift x x)) := funext hg2
      rw [this]
      exact hi2
    show Real.sqrt (∫ z, g z ∂((2⁻¹ : ℝ≥0∞) • (dV.map ψ + dV.map (conjPt ∘ ψ)))) = _
    rw [integral_smul_measure, integral_add_measure hI1 hI2, integral_map hψm.aemeasurable hgm1,
      integral_map hcm.aemeasurable hgm2]
    simp only [hg1, hg2, hΦdef]
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul, one_div]
end PowerBlockMeasure
end GroundTheory.Heights₂.Heights.HilbertSamuel
