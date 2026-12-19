-- Prove2me | solution 1 for TestableSanitization.Robust.lemma_34
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-19T06:17:42.040311+00:00
-- url     : https://prove2.me/submissions/9d805a59-253c-447c-914a-8f31fa3e28d6

import Mathlib
import Definitions.hex_07.hex_a8.Def_TestableSanitization_Robust_Boundary

open MeasureTheory
open Metric Set
open TestableSanitization.Robust

theorem solution (d : ℕ) (hd : 1 ≤ d) (R : ℝ) (hR : 0 < R) (x x' : Pt d) :
    tvDist (ballLaw x R) (ballLaw x' R) ≤
        ENNReal.ofReal (min 1 (kappa (d - 1) / kappa d * (‖x - x'‖ / R))) ∧
      kappa (d - 1) / kappa d =
        Real.Gamma ((d : ℝ) / 2 + 1) / (Real.sqrt Real.pi * Real.Gamma (((d : ℝ) + 1) / 2)) ∧
      kappa (d - 1) / kappa d ≤ Real.sqrt (((d : ℝ) + 1) / (2 * Real.pi)) ∧
      tvDist (ballLaw x R) (ballLaw x' R) ≤
        ENNReal.ofReal (min 1 (Real.sqrt (((d : ℝ) + 1) / (2 * Real.pi)) * (‖x - x'‖ / R))) := by


  have kv (n : ℕ) : volume (closedBall (0 : Pt n) 1) = ENNReal.ofReal (kappa n) := by
    cases n with
    | zero =>
      rw [volume_euclideanSpace_eq_dirac]
      simp [kappa]
    | succ m =>
      rw [EuclideanSpace.volume_closedBall]
      simp [kappa,Real.sqrt_eq_rpow,← Real.rpow_mul_natCast Real.pi_pos.le,div_eq_mul_inv,mul_comm]
  let B := closedBall (0 : Pt d) 1
  let C := closedBall (0 : Pt (d-1)) 1
  let W := WithLp 2 (Pt (d-1) × ℝ)
  have hdim : Module.finrank ℝ W = d := by
    rw [(WithLp.linearEquiv 2 ℝ (Pt (d-1) × ℝ)).finrank_eq]
    simp [Pt,Module.finrank_prod]
    omega
  let J : W ≃ₗᵢ[ℝ] Pt d :=
    ((stdOrthonormalBasis ℝ W).reindex (finCongr hdim)).repr
  have loss (v : Pt d) :
      volume (B \ closedBall v 1) ≤ ENNReal.ofReal ‖v‖ * volume C := by
    let u := WithLp.toLp 2 ((0 : Pt (d-1)), ‖v‖)
    have hu : ‖J u‖ = ‖v‖ := by
      rw [J.norm_map,← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),WithLp.prod_norm_sq_eq_of_L2]
      simp [u]
    let K := J.trans (Submodule.reflection (ℝ ∙ (J u - v))ᗮ)
    have hK : K u = v := Submodule.reflection_sub hu
    let F := fun p : Pt (d-1) × ℝ => K (WithLp.toLp 2 p)
    have hp : MeasurePreserving F volume volume :=
      K.measurePreserving.comp (WithLp.volume_preserving_toLp _ _)
    have hm : MeasurableSet (B \ closedBall v 1) :=
      measurableSet_closedBall.diff measurableSet_closedBall
    rw [← hp.measure_preimage hm.nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_apply (hp.measurable hm)]
    conv_rhs => rw [← lintegral_indicator_const measurableSet_closedBall]
    apply lintegral_mono
    intro z
    let a := Real.sqrt (1 - ‖z‖^2)
    have bounds (t : ℝ) (ht : F (z,t) ∈ B \ closedBall v 1) :
        z ∈ C ∧ t ∈ Icc (-a) (-a + ‖v‖) := by
      have h1 := ht.1
      have h2 := ht.2
      simp only [F,mem_closedBall,dist_eq_norm,not_le] at h2
      rw [← hK, ← map_sub, K.norm_map] at h2
      have h2' := (sq_lt_sq₀ zero_le_one (norm_nonneg _)).mpr h2
      rw [WithLp.prod_norm_sq_eq_of_L2] at h2'
      simp [u,Real.norm_eq_abs] at h2'
      change 1 < ‖z - (0 : Pt (d-1))‖^2 + (t - ‖v‖)^2 at h2'
      rw [sub_zero] at h2'
      have h1' : ‖WithLp.toLp 2 (z,t)‖ ≤ 1 := by
        simpa [B,F,mem_closedBall] using h1
      have h3 := pow_le_pow_left₀ (norm_nonneg _) h1' 2
      rw [WithLp.prod_norm_sq_eq_of_L2] at h3
      simp [Real.norm_eq_abs] at h3
      have ha : a^2 = 1 - ‖z‖^2 := Real.sq_sqrt (by nlinarith)
      have ha0 : 0 ≤ a := Real.sqrt_nonneg _
      have ht1 : t ≤ a := by nlinarith
      refine ⟨?_,by constructor <;> nlinarith [norm_nonneg v]⟩
      simp [C,mem_closedBall]
      nlinarith
    by_cases hz : z ∈ C
    · rw [indicator_of_mem hz]
      refine (measure_mono (t := Icc (-a) (-a+‖v‖)) (fun t ht => (bounds t ht).2)).trans ?_
      rw [Real.volume_Icc]
      simp
    · rw [indicator_of_notMem hz]
      exact (measure_mono (t := ∅) (fun t ht => (hz (bounds t ht).1).elim)).trans (by simp)
  have kp (n : ℕ) : 0 < kappa n := by
    unfold kappa
    exact div_pos (by positivity) (Real.Gamma_pos_of_pos (by positivity))
  have cmp (y z : Pt d) (A : Set (Pt d)) (hm : MeasurableSet A) :
      (ballLaw y R A).toReal - (ballLaw z R A).toReal ≤
      kappa (d-1) / kappa d * (‖y-z‖ / R) := by
    let v := R⁻¹ • (z-y)
    let E := fun a : Pt d => {w : Pt d | a + R • w ∈ A} ∩ B
    have hsub : E y ⊆ ((fun w => -v + w) ⁻¹' E z) ∪ (B \ closedBall v 1) := by
      rintro w ⟨hw,hb⟩
      by_cases h : w ∈ closedBall v 1
      · left
        change z + R • (-v + w) ∈ A ∧ -v + w ∈ B
        have heq : z + R • (-v+w) = y + R • w := by
          unfold v
          rw [smul_add,smul_neg,smul_inv_smul₀ hR.ne']
          abel
        rw [heq]
        exact ⟨hw,by simpa [B,mem_closedBall,dist_eq_norm,sub_eq_neg_add] using h⟩
      · exact Or.inr ⟨hb,h⟩
    have h := (measure_mono (μ := volume) hsub).trans (measure_union_le _ _)
    rw [measure_preimage_add] at h
    have fin (a : Pt d) : volume (E a) ≠ ⊤ :=
      ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono inter_subset_right)
    have h' := h.trans (add_le_add le_rfl (loss v))
    rw [show volume C = _ from kv (d-1)] at h'
    have hh := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨fin z,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩) h'
    rw [ENNReal.toReal_add (fin z) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_ofReal (kp _).le] at hh
    have law (a : Pt d) : (ballLaw a R A).toReal = (kappa d)⁻¹ * (volume (E a)).toReal := by
      unfold ballLaw U RegretBandits.Nonlinear.uniformBall
      rw [Measure.map_apply (by fun_prop) hm,Measure.smul_apply,Measure.restrict_apply' measurableSet_closedBall,
        smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_inv,kv,ENNReal.toReal_ofReal (kp _).le]
      rfl
    rw [law,law,← mul_sub]
    refine (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr hh) (inv_nonneg.mpr (kp d).le)).trans_eq ?_
    unfold v
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),norm_sub_rev]
    ring
  have htv : tvDist (ballLaw x R) (ballLaw x' R) ≤
      ENNReal.ofReal (min 1 (kappa (d-1) / kappa d * (‖x-x'‖ / R))) := by
    apply iSup_le
    intro A
    apply iSup_le
    intro hm
    have ub (a : Pt d) : (ballLaw a R A).toReal ≤ 1 := by
      rw [ballLaw,Measure.map_apply (by fun_prop) hm]
      exact measureReal_le_one
    apply ENNReal.ofReal_le_ofReal
    apply le_min
    · rw [abs_sub_le_iff]
      exact ⟨(sub_le_self _ ENNReal.toReal_nonneg).trans (ub x),
        (sub_le_self _ ENNReal.toReal_nonneg).trans (ub x')⟩
    · rw [abs_sub_le_iff]
      exact ⟨cmp x x' A hm, by rw [norm_sub_rev]; exact cmp x' x A hm⟩
  refine ⟨htv,?_⟩
  let a := ((d:ℝ)+1)/2
  have ha : 0 < a := by unfold a; positivity
  have hg := Real.Gamma_pos_of_pos ha
  have hg' := Real.Gamma_pos_of_pos (show 0 < (d:ℝ)/2+1 by positivity)
  have hp := Real.pi_pos
  have hr : kappa (d-1) / kappa d =
      Real.Gamma ((d:ℝ)/2+1) / (Real.sqrt Real.pi * Real.Gamma a) := by
    have hex : (d:ℝ)/2 = ((d:ℝ)-1)/2 + 1/2 := by ring
    have he : Real.pi ^ ((d:ℝ)/2) =
        Real.pi ^ (((d:ℝ)-1)/2) * Real.sqrt Real.pi := by
      rw [hex,Real.rpow_add hp, Real.sqrt_eq_rpow]
    unfold kappa
    rw [Nat.cast_sub hd,Nat.cast_one,show ((d:ℝ)-1)/2+1 = a by unfold a; ring,he]
    field_simp
  have hbound : kappa (d-1) / kappa d ≤ Real.sqrt (((d:ℝ)+1)/(2*Real.pi)) := by
    have hc := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma ha
      (show 0 < a+1 by positivity) one_half_pos one_half_pos (by norm_num)
    rw [show 1/2*a+1/2*(a+1) = (d:ℝ)/2+1 by unfold a; ring,
      Real.Gamma_add_one ha.ne',← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow,
      Real.sqrt_mul ha.le] at hc
    have hmul : Real.Gamma ((d:ℝ)/2+1) ≤ Real.sqrt a * Real.Gamma a := by
      refine hc.trans_eq ?_
      rw [mul_left_comm,← sq,Real.sq_sqrt hg.le]
    rw [hr,show ((d:ℝ)+1)/(2*Real.pi) = a/Real.pi by unfold a; ring,
      Real.sqrt_div ha.le,div_le_iff₀ (by positivity)]
    exact hmul.trans_eq (by field_simp)
  refine ⟨hr,hbound,htv.trans (ENNReal.ofReal_le_ofReal (min_le_min le_rfl ?_))⟩
  exact mul_le_mul_of_nonneg_right hbound (by positivity)
