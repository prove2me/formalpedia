-- Prove2me | solution 1 for TestableSanitization.Robust.lemma_10
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-19T05:57:33.234573+00:00
-- url     : https://prove2.me/submissions/3792f325-a677-4cee-b991-ae2c800595ff

import Theorems.hex_48.hex_e7.Thm_TestableSanitization_Robust_lemma_38
import Mathlib
import Definitions.hex_07.hex_a8.Def_TestableSanitization_Robust_Boundary
import Definitions.hex_79.hex_33.Def_TestableSanitization_Robust_Params

open MeasureTheory
open TestableSanitization.Robust

theorem solution (d : ℕ) (hd : 1 ≤ d) (r L e : ℝ) (hr : 0 < r) (hL : r < L) (he : 0 < e)
    (he' : e ≤ 1 / 8) (f : Pt d → ℝ) (hf : IsClassifier f) (x : Pt d)
    (hx : lns f L x ≤ bParam d L r) :
    ∀ y ∈ Metric.closedBall x r,
      (ballLaw 0 (sParam d L r) {w | f (y + w) ≠ f x}).toReal + e < 2 / 5 := by


  intro y hy
  let v := y - x
  have hv : ‖v‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm,v] using hy
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast hd
  have hL0 := hr.trans hL
  let s := sParam d L r
  have hs : 0 < s := by
    unfold s sParam
    rw [sub_pos, Real.lt_sqrt (by positivity), div_pow, Real.sq_sqrt hd0.le, mul_pow]
    norm_num
    nlinarith
  let t := 4*s / Real.sqrt d
  have ht : 0 < t := by unfold t; positivity
  have hsq : s^2 + 2*(r*t) + r^2 = L^2 := by
    have h : (s + 4*r / Real.sqrt d)^2 = L^2-r^2+16*r^2/d := by
      unfold s sParam
      rw [sub_add_cancel, Real.sq_sqrt (by have : 0 < L^2-r^2 := by nlinarith
                                           positivity)]
    rw [add_sq, div_pow, Real.sq_sqrt hd0.le, mul_pow] at h
    unfold t
    simp only [div_eq_mul_inv] at h ⊢
    linarith only [h]
  let T := {z : Pt d | r*t < inner ℝ (s • z) v}
  have hT : U d T ≤ ENNReal.ofReal (1/32) := by
    by_cases h : v = 0
    · have hrt := (mul_pos hr ht).not_gt
      simp [T,h,hrt]
    let u := ‖v‖⁻¹ • v
    have hu : ‖u‖ = 1 := by
      unfold u
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
    have hp := (lemma_38 d hd s hs u hu).2.2 t ht
    have heq : s^2/(2*d*t^2) = 1/32 := by
      unfold t
      rw [div_pow,Real.sq_sqrt hd0.le]
      field_simp
      ring
    rw [heq,ballLaw,Measure.map_apply (by fun_prop)
      (measurableSet_lt measurable_const (by fun_prop))] at hp
    refine le_trans (measure_mono ?_) hp
    intro z hz
    change r*t < inner ℝ (s • z) v at hz
    change t < inner ℝ (0 + s • z) (‖v‖⁻¹ • v)
    rw [zero_add,real_inner_smul_right,inv_mul_eq_div,lt_div_iff₀ (norm_pos_iff.mpr h)]
    nlinarith
  let B := Metric.closedBall (0 : Pt d) 1
  let A := {z : Pt d | f (x + L • z) ≠ f x}
  let q := s/L
  have hq : 0 < q := div_pos hs hL0
  let F := fun z : Pt d => L⁻¹ • v + q • z
  let C := F ⁻¹' (A ∩ B)
  have hC : U d C ≤ ENNReal.ofReal (1/32) := by
    have hvol : volume C = ENNReal.ofReal ((q^d)⁻¹) * volume (A ∩ B) := by
      change volume ((fun z : Pt d => q • z) ⁻¹' ((fun w => L⁻¹ • v + w) ⁻¹' (A ∩ B))) = _
      rw [Measure.addHaar_preimage_smul volume hq.ne',measure_preimage_add]
      simp [Pt,abs_of_pos hq]
    have hle : U d C ≤ ENNReal.ofReal ((q^d)⁻¹) * U d A := by
      simp only [U,RegretBandits.Nonlinear.uniformBall,Measure.smul_apply,
        Measure.restrict_apply' measurableSet_closedBall,smul_eq_mul]
      change (volume B)⁻¹ * volume (C ∩ B) ≤ _
      refine (mul_le_mul_right (measure_mono Set.inter_subset_left) _).trans ?_
      rw [hvol]
      exact le_of_eq (mul_left_comm _ _ _)
    have ha : U d A ≤ ENNReal.ofReal (1/32*q^d) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top (U d) A)]
      exact ENNReal.ofReal_le_ofReal hx
    refine hle.trans ((mul_le_mul_right ha _).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    field_simp
    exact le_rfl
  have hm : MeasurableSet {w : Pt d | f (y+w) ≠ f x} :=
    (measurableSet_eq_fun (hf.1.comp (measurable_const.add measurable_id)) measurable_const).compl
  unfold ballLaw
  rw [Measure.map_apply (by fun_prop) hm]
  simp only [Set.preimage_ofPred_eq, zero_add]
  let E := {z : Pt d | f (y + s • z) ≠ f x}
  have hsub : E ∩ B ⊆ C ∪ T := by
    rintro z ⟨hz,hb⟩
    apply or_iff_not_imp_right.mpr
    intro h
    have hi : inner ℝ (s • z) v ≤ r*t := le_of_not_gt h
    have hz1 : ‖z‖ ≤ 1 := by simpa [B,Metric.mem_closedBall] using hb
    have hz2 : ‖s • z‖ ≤ s := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs]; nlinarith
    have hn : ‖s • z + v‖ ≤ L := by
      have ha := pow_le_pow_left₀ (norm_nonneg _) hz2 2
      have hv2 := pow_le_pow_left₀ (norm_nonneg _) hv 2
      nlinarith [norm_add_sq_real (s • z) v]
    have hF : F z = L⁻¹ • (s • z + v) := by
      rw [smul_add,smul_smul,add_comm]
      simp [F,q,div_eq_mul_inv,mul_comm]
    change F z ∈ A ∩ B
    rw [hF]
    constructor
    · change f (x + L • (L⁻¹ • (s • z + v))) ≠ f x
      rw [smul_inv_smul₀ hL0.ne',show x + (s • z + v) = y + s • z by unfold v; abel]
      exact hz
    · rw [show B = _ from rfl,Metric.mem_closedBall,dist_zero_right,norm_smul,
        Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_eq_div]
      exact (div_le_one hL0).mpr hn
  have heB : U d E = U d (E ∩ B) := by
    simp only [U,RegretBandits.Nonlinear.uniformBall,Measure.smul_apply,
      Measure.restrict_apply' measurableSet_closedBall,B,Set.inter_assoc,Set.inter_self]
  have hp := (measure_mono (μ := U d) hsub).trans ((measure_union_le C T).trans (add_le_add hC hT))
  rw [← heB,← ENNReal.ofReal_add (by norm_num) (by norm_num)] at hp
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hp
  rw [ENNReal.toReal_ofReal (by norm_num)] at hh
  change (U d E).toReal + e < 2/5
  linarith
