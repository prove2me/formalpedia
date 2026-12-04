-- Prove2me | solution 1 for RoughSurfaceScattering.point_source_model_bound
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T14:39:43.981156+00:00
-- url     : https://prove2.me/submissions/07b41cba-5b0f-4ad1-90cb-582a8d2cde0e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_a6.hex_49.Thm_RoughSurfaceScattering_point_source_model_bound_phi0
import Theorems.hex_03.hex_09.Thm_RoughSurfaceScattering_phi_diff_h1_uniform
import Theorems.hex_ad.hex_3e.Thm_RoughSurfaceScattering_h1Norm_sub_le
import Theorems.hex_6b.hex_2f.Thm_RoughSurfaceScattering_phi_contDiffOn

open MeasureTheory
open RoughSurfaceScattering

lemma psm_abs_coord_le_norm (v : R2) (i : Fin 2) : |v i| ≤ ‖v‖ := by
  have h := EuclideanSpace.norm_sq_eq v
  rw [Fin.sum_univ_two] at h
  have h0 : |v i| ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [h, sq_abs]
    fin_cases i
    · simp only [Fin.zero_eta, Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg (v 1)]
    · simp only [Fin.mk_one, Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg (v 0)]
  exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp h0

lemma psm_normal_norm (f : ℝ → ℝ) (s : ℝ) : ‖normal f s‖ = 1 := by
  have hpos : 0 < arcDen f s := Real.sqrt_pos.mpr (by positivity)
  have hpt : ‖pt (deriv f s) (-1)‖ = arcDen f s := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [pt, arcDen]
    ring_nf
  rw [normal, norm_smul, hpt, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']

lemma psm_cone_above_interface (f : ℝ → ℝ) (s0 : ℝ) (hf : DifferentiableAt ℝ f s0) :
    ∃ r > (0 : ℝ), ∀ v : R2, v ≠ 0 → ‖v‖ < r →
      ‖v‖ ≤ -(2 * @inner ℝ R2 _ v (normal f s0)) → gpt f s0 + v ∈ Dplus f := by
  set d := deriv f s0 with hd
  set a := arcDen f s0 with ha
  have hapos : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have hlo := hf.hasDerivAt.isLittleO
  have hev := hlo.def (c := a / 4) (by positivity)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨r, hr, fun v hv0 hvr hcone => ?_⟩
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hinner : @inner ℝ R2 _ v (normal f s0) = a⁻¹ * (d * v 0 - v 1) := by
    simp [normal, pt, ← ha, ← hd, PiLp.inner_apply, Fin.sum_univ_two, inner_smul_right]
    ring_nf
    try simp
  rw [hinner] at hcone
  have hkey : a * ‖v‖ ≤ 2 * (v 1 - d * v 0) := by
    have := mul_le_mul_of_nonneg_left hcone hapos.le
    calc a * ‖v‖ ≤ a * -(2 * (a⁻¹ * (d * v 0 - v 1))) := this
      _ = 2 * (v 1 - d * v 0) := by field_simp; ring
  have h0 := psm_abs_coord_le_norm v 0
  have hdist : dist (s0 + v 0) s0 < r := by
    rw [Real.dist_eq, add_sub_cancel_left]; linarith
  have htay := hball hdist
  simp only [add_sub_cancel_left, Real.norm_eq_abs, smul_eq_mul] at htay
  have hup : f (s0 + v 0) ≤ f s0 + v 0 * d + a / 4 * |v 0| := by
    have := (abs_le.mp htay).2
    linarith
  show f ((gpt f s0 + v) 0) < (gpt f s0 + v) 1
  simp only [gpt, pt, PiLp.add_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have : a / 4 * |v 0| ≤ a / 4 * ‖v‖ := mul_le_mul_of_nonneg_left h0 (by positivity)
  nlinarith

lemma psm_phi0 (x z : R2) :
    Phi 0 x z = ((-(1 / (4 * Real.pi)) * Real.log (‖x - z‖ ^ 2) : ℝ) : ℂ) := by
  simp only [Phi, if_true]
  congr 1
  rw [Real.log_pow, show (1:ℝ) / ‖x - z‖ = ‖x - z‖⁻¹ from one_div _, Real.log_inv]
  push_cast
  field_simp
  ring

lemma psm_phi0_contDiffOn (z : R2) : ContDiffOn ℝ 1 (fun x => Phi 0 x z) {x | x ≠ z} := by
  have h1 : ContDiffOn ℝ 1 (fun x : R2 => Real.log (‖x - z‖ ^ 2)) {x | x ≠ z} := by
    refine ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).contDiffOn.log ?_
    intro x hx
    have : 0 < ‖x - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
    simp only [Function.comp_apply, id]
    positivity
  have h3 : ContDiffOn ℝ 1 (fun x : R2 => -(1 / (4 * Real.pi)) * Real.log (‖x - z‖ ^ 2))
      {x | x ≠ z} := contDiffOn_const.mul h1
  have h2 := Complex.ofRealCLM.contDiff.comp_contDiffOn h3
  refine h2.congr fun x _ => ?_
  rw [psm_phi0]; rfl

theorem solution (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f)
    (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hf2 : IsC2Lambda lam f)
    (kp km μ : ℝ) (hpar : ParamCond kp km μ) (s0 : ℝ) :
    ∃ δ0 > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < δ0 →
      ∀ D0 : Set R2, IsC2LambdaDomain lam D0 →
        Metric.ball (gpt f s0) (2 * δ) ∩ Dminus f ⊆ D0 → D0 ⊆ Dminus f →
        ∃ χ : R2 → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
          (∀ x ∈ Metric.ball (gpt f s0) 1, χ x = 1) ∧
        ∃ W : ℕ → (R2 → ℂ) × (R2 → ℂ),
          (∀ j : ℕ, 1 ≤ j → IsTSPSolution f kp km μ
            (fun s => ((μ⁻¹ - 1 : ℝ) : ℂ) * (χ (gpt f s) : ℂ) *
              Phi kp (gpt f s) (gpt f s0 - (δ / (j : ℝ)) • normal f s0))
            (fun _ => 0) (W j).1 (W j).2) ∧
          ∃ C : ℝ, ∀ j : ℕ, 1 ≤ j →
            h1Norm D0 (fun x => (W j).2 x - (((μ - 1) / (μ * (μ + 1)) : ℝ) : ℂ) *
              Phi km x (gpt f s0 - (δ / (j : ℝ)) • normal f s0)) ≤ ENNReal.ofReal C := by
  obtain ⟨r, hr, hcone⟩ := psm_cone_above_interface f s0 (hf.1 s0)
  obtain ⟨δ1, hδ1, hS⟩ := point_source_model_bound_phi0 f hf lam hlam0 hlam1 hf2 kp km μ hpar s0
  have hkm : 0 < km := hpar.2.1
  refine ⟨min (min r δ1) 1, lt_min (lt_min hr hδ1) one_pos,
    fun δ hδ hδ0 D0 hD0 hball hsub => ?_⟩
  have hδr : δ < r := lt_of_lt_of_le hδ0 ((min_le_left _ _).trans (min_le_left _ _))
  have hδ1' : δ < δ1 := lt_of_lt_of_le hδ0 ((min_le_left _ _).trans (min_le_right _ _))
  have hδ1'' : δ < 1 := lt_of_lt_of_le hδ0 (min_le_right _ _)
  obtain ⟨χ, hχ1, hχ2, hχ3, W, hW, CS, hCS⟩ := hS δ hδ hδ1' D0 hD0 hball hsub
  set c : ℂ := (((μ - 1) / (μ * (μ + 1)) : ℝ) : ℂ)
  obtain ⟨CD, hCD⟩ := phi_diff_h1_uniform km hkm.le D0 hD0.1 hD0.2.2.1 (gpt f s0) c
  refine ⟨χ, hχ1, hχ2, hχ3, W, hW, max CS 0 + max CD 0, fun j hj => ?_⟩
  have hn1 := psm_normal_norm f s0
  have hn0 : normal f s0 ≠ 0 := fun h => by rw [h, norm_zero] at hn1; exact zero_ne_one hn1
  set xj := gpt f s0 - (δ / (j : ℝ)) • normal f s0 with hxjdef
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have ht : 0 < δ / (j : ℝ) := by positivity
  have htδ : δ / (j : ℝ) ≤ δ := div_le_self hδ.le hj'
  have hnv : ‖-((δ / (j : ℝ)) • normal f s0)‖ = δ / j := by
    rw [norm_neg, norm_smul, hn1, mul_one, Real.norm_eq_abs, abs_of_pos ht]
  have hxj : xj ∈ Dplus f := by
    have := hcone (-((δ / (j : ℝ)) • normal f s0))
      (by rw [neg_ne_zero]; exact smul_ne_zero ht.ne' hn0)
      (by rw [hnv]; linarith)
      (by
        rw [hnv, inner_neg_left, inner_smul_left, real_inner_self_eq_norm_sq, hn1]
        simp only [one_pow, mul_one, RCLike.conj_to_real]
        linarith)
    rwa [← sub_eq_add_neg] at this
  have hxjb : xj ∈ Metric.ball (gpt f s0) 1 := by
    rw [Metric.mem_ball, dist_eq_norm, hxjdef, sub_sub_cancel_left, hnv]; linarith
  have hxjD : xj ∉ D0 := fun h => by
    have h1 := hsub h
    simp only [Dminus, Dplus, Set.mem_setOf_eq] at h1 hxj
    linarith
  have hsubD : D0 ⊆ {x | x ≠ xj} := fun x hx h => hxjD (h ▸ hx)
  obtain ⟨-, -, -, -, -, -, -, hWm, -⟩ := hW j hj
  have hΦk := (phi_contDiffOn km hkm xj).mono hsubD
  have hΦ0 := (psm_phi0_contDiffOn xj).mono hsubD
  have hv : ContDiffOn ℝ 1 (fun x => (W j).2 x - c * Phi 0 x xj) D0 :=
    ((hWm.of_le (by norm_num)).mono hsub).sub (contDiffOn_const.mul hΦ0)
  have hw : ContDiffOn ℝ 1 (fun x => c * (Phi km x xj - Phi 0 x xj)) D0 :=
    contDiffOn_const.mul (hΦk.sub hΦ0)
  have htri := h1Norm_sub_le D0 hD0.1 _ _ hv hw
  have heq : (fun x => ((W j).2 x - c * Phi 0 x xj) - c * (Phi km x xj - Phi 0 x xj)) =
      fun x => (W j).2 x - c * Phi km x xj := by
    funext x; ring
  rw [heq] at htri
  refine htri.trans ?_
  rw [ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _)]
  exact add_le_add ((hCS j hj).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
    ((hCD xj hxjb).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
