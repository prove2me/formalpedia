-- Prove2me | solution 1 for RoughSurfaceScattering.helmholtz_radial_mean
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-04T05:51:25.998144+00:00
-- url     : https://prove2.me/submissions/8a225d65-dbe5-427f-b49b-c38066090421
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_dc.hex_19.Thm_RoughSurfaceScattering_helmholtz_circle_mean

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering

namespace RMF

lemma norm_pt_polar (s θ : ℝ) : ‖pt (s * Real.cos θ) (s * Real.sin θ)‖ = |s| := by
  rw [EuclideanSpace.norm_eq]
  simp only [pt, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one, Real.sqrt_sq_eq_abs]

lemma polar (f : R2 → ℂ) :
    ∫ y, f y = ∫ q in polarCoord.target, q.1 • f (pt (q.1 * Real.cos q.2) (q.1 * Real.sin q.2)) := by
  set E : R2 ≃ᵐ ℝ × ℝ := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have hE : MeasurePreserving E volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
      (volume_preserving_finTwoArrow ℝ)
  have hEs : ∀ z : ℝ × ℝ, E.symm z = pt z.1 z.2 := by
    intro z; ext i; fin_cases i <;> rfl
  rw [← hE.symm.integral_comp' f, ← integral_comp_polarCoord_symm]
  refine setIntegral_congr_fun polarCoord.open_target.measurableSet fun q _ => ?_
  simp only [hEs, polarCoord, OpenPartialHomeomorph.mk_coe_symm, PartialEquiv.coe_symm_mk]

lemma polar_fubini (F : R2 → ℂ) (δ : ℝ) (hδ : 0 < δ)
    (hc : ContinuousOn F (Metric.closedBall 0 δ)) (hz : ∀ y : R2, δ ≤ ‖y‖ → F y = 0) :
    ∫ y, F y = ∫ s in Ioi (0 : ℝ), ∫ θ in Ioo (-Real.pi) Real.pi,
      (s : ℂ) * F (pt (s * Real.cos θ) (s * Real.sin θ)) := by
  rw [polar, polarCoord_target, Measure.volume_eq_prod]
  set G : ℝ × ℝ → ℂ := fun q => q.1 • F (pt (q.1 * Real.cos q.2) (q.1 * Real.sin q.2)) with hG
  have hpc : Continuous fun q : ℝ × ℝ => pt (q.1 * Real.cos q.2) (q.1 * Real.sin q.2) := by
    have e : (fun q : ℝ × ℝ => pt (q.1 * Real.cos q.2) (q.1 * Real.sin q.2)) =
        fun q => (q.1 * Real.cos q.2) • pt 1 0 + (q.1 * Real.sin q.2) • pt 0 1 := by
      funext q; ext i; fin_cases i <;> simp [pt]
    rw [e]; fun_prop
  have hK : IntegrableOn G (Icc 0 δ ×ˢ Icc (-Real.pi) Real.pi) (volume.prod volume) := by
    have hcomp : IsCompact (Icc 0 δ ×ˢ Icc (-Real.pi) Real.pi) := isCompact_Icc.prod isCompact_Icc
    refine ContinuousOn.integrableOn_compact (μ := volume.prod volume) hcomp ?_
    refine continuousOn_fst.smul (hc.comp hpc.continuousOn fun q hq => ?_)
    rw [Metric.mem_closedBall, dist_zero_right, norm_pt_polar, abs_of_nonneg hq.1.1]
    exact hq.1.2
  have hint : IntegrableOn G (Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi) (volume.prod volume) := by
    refine hK.of_forall_diff_eq_zero (measurableSet_Ioi.prod measurableSet_Ioo) fun q hq => ?_
    have h1 : δ < q.1 := by
      by_contra hh
      exact hq.2 ⟨⟨le_of_lt hq.1.1, le_of_not_gt hh⟩, ⟨le_of_lt hq.1.2.1, le_of_lt hq.1.2.2⟩⟩
    rw [hG]; dsimp only
    rw [hz _ (by rw [norm_pt_polar, abs_of_pos hq.1.1]; exact h1.le), smul_zero]
  rw [setIntegral_prod G hint]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
  simp [hG, Complex.real_smul]

end RMF

open RMF in
theorem solution (k : ℝ) :
    ∃ δ0 > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ ≤ δ0 → ∀ h : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) h →
      (∀ s, 0 ≤ h s) → (∀ s, δ ^ 2 ≤ s → h s = 0) → 0 < ∫ y : R2, h (‖y‖ ^ 2) →
      ∃ c : ℂ, c ≠ 0 ∧ ∀ (V : Set R2) (w : R2 → ℂ), IsOpen V → ContDiffOn ℝ 2 w V →
        IsHelmholtzOn V k w → ∀ x : R2, Metric.closedBall x δ ⊆ V →
          ∫ y, (h (‖y‖ ^ 2) : ℂ) * w (x - y) = c * w x := by
  obtain ⟨J, hJc, hJ0, hJ⟩ := helmholtz_circle_mean k
  obtain ⟨δ0, hδ0, hδ0J⟩ := Metric.continuousAt_iff.mp hJc.continuousAt (1 / 2) (by norm_num)
  refine ⟨δ0, hδ0, fun δ hδ hδδ0 h hh hh0 hhz hpos => ?_⟩
  have hcont : Continuous h := hh.continuous
  have hz : ∀ s : ℝ, δ ≤ |s| → h (s ^ 2) = 0 := fun s hs =>
    hhz _ ((pow_le_pow_left₀ hδ.le hs 2).trans_eq (sq_abs s))
  have hzn : ∀ y : R2, δ ≤ ‖y‖ → h (‖y‖ ^ 2) = 0 := fun y hy =>
    hhz _ (pow_le_pow_left₀ hδ.le hy 2)
  set c : ℂ := ∫ s in Ioi (0 : ℝ), ((2 * Real.pi * s * h (s ^ 2) : ℝ) : ℂ) * J s with hc
  refine ⟨c, ?_, ?_⟩
  · -- c ≠ 0 since Re c ≥ (1/2) ∫ h(|y|^2) > 0
    set A : ℝ := ∫ s in Ioi (0 : ℝ), 2 * Real.pi * s * h (s ^ 2) with hA
    have hhc : ContinuousOn (fun y : R2 => ((h (‖y‖ ^ 2) : ℝ) : ℂ)) (Metric.closedBall 0 δ) :=
      (Complex.continuous_ofReal.comp (hcont.comp (continuous_norm.pow 2))).continuousOn
    have hP := polar_fubini (fun y : R2 => ((h (‖y‖ ^ 2) : ℝ) : ℂ)) δ hδ hhc
      (fun y hy => by simp [hzn y hy])
    have hAeq : (∫ y : R2, h (‖y‖ ^ 2)) = A := by
      apply Complex.ofReal_injective
      rw [← integral_complex_ofReal, hP, hA, ← integral_complex_ofReal]
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
      simp only [norm_pt_polar, abs_of_pos (show (0 : ℝ) < s from hs), sq_abs]
      rw [setIntegral_const]
      simp [Real.volume_Ioo]
      rw [max_eq_left (by positivity)]
      push_cast; ring
    have hApos : 0 < A := hAeq ▸ hpos
    -- integrability of the real density on Ioi 0
    have hdens : IntegrableOn (fun s : ℝ => 2 * Real.pi * s * h (s ^ 2)) (Ioi 0) := by
      have : IntegrableOn (fun s : ℝ => 2 * Real.pi * s * h (s ^ 2)) (Icc 0 δ) :=
        (by fun_prop : Continuous fun s : ℝ => 2 * Real.pi * s * h (s ^ 2)).continuousOn.integrableOn_compact
          isCompact_Icc
      refine this.of_forall_diff_eq_zero measurableSet_Ioi fun s hs => ?_
      have : δ < s := by
        by_contra hh'; exact hs.2 ⟨le_of_lt hs.1, le_of_not_gt hh'⟩
      rw [hz s (by rw [abs_of_pos (lt_trans hδ this)]; exact this.le), mul_zero]
    have hcI : IntegrableOn (fun s : ℝ => ((2 * Real.pi * s * h (s ^ 2) : ℝ) : ℂ) * J s) (Ioi 0) := by
      have : IntegrableOn (fun s : ℝ => ((2 * Real.pi * s * h (s ^ 2) : ℝ) : ℂ) * J s) (Icc 0 δ) :=
        ((Complex.continuous_ofReal.comp (by fun_prop : Continuous fun s : ℝ =>
          2 * Real.pi * s * h (s ^ 2))).mul hJc).continuousOn.integrableOn_compact isCompact_Icc
      refine this.of_forall_diff_eq_zero measurableSet_Ioi fun s hs => ?_
      have : δ < s := by
        by_contra hh'; exact hs.2 ⟨le_of_lt hs.1, le_of_not_gt hh'⟩
      rw [hz s (by rw [abs_of_pos (lt_trans hδ this)]; exact this.le)]; simp
    have hre : c.re = ∫ s in Ioi (0 : ℝ), 2 * Real.pi * s * h (s ^ 2) * (J s).re := by
      have h2 := integral_re hcI
      simp only [RCLike.re_to_complex] at h2
      rw [hc, ← h2]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
      simp [Complex.mul_re]
    have hge : (1 / 2) * A ≤ c.re := by
      rw [hre, hA, ← integral_const_mul]
      refine setIntegral_mono_on (hdens.const_mul _) ?_ measurableSet_Ioi fun s hs => ?_
      · have : IntegrableOn (fun s : ℝ => 2 * Real.pi * s * h (s ^ 2) * (J s).re) (Icc 0 δ) :=
          ((by fun_prop : Continuous fun s : ℝ => 2 * Real.pi * s * h (s ^ 2)).mul
            (Complex.continuous_re.comp hJc)).continuousOn.integrableOn_compact isCompact_Icc
        refine this.of_forall_diff_eq_zero measurableSet_Ioi fun s hs => ?_
        have : δ < s := by
          by_contra hh'; exact hs.2 ⟨le_of_lt hs.1, le_of_not_gt hh'⟩
        rw [hz s (by rw [abs_of_pos (lt_trans hδ this)]; exact this.le)]; simp
      · have hs0 : (0 : ℝ) < s := hs
        have hdn : 0 ≤ 2 * Real.pi * s * h (s ^ 2) := by
          have := hh0 (s ^ 2); positivity
        by_cases hsd : s < δ
        · have hd : dist (J s) (J 0) < 1 / 2 := hδ0J (by
            rw [Real.dist_eq, sub_zero, abs_of_pos hs0]; linarith)
          rw [hJ0, Complex.dist_eq] at hd
          have hre1 : 1 / 2 ≤ (J s).re := by
            have := Complex.abs_re_le_norm (J s - 1)
            rw [Complex.sub_re, Complex.one_re] at this
            have := neg_abs_le ((J s).re - 1)
            linarith
          nlinarith
        · rw [hz s (by rw [abs_of_pos hs0]; exact not_lt.mp hsd)]; simp
    intro hc0
    rw [hc0, Complex.zero_re] at hge
    linarith
  · intro V w hV hw hH x hxV
    have hwc : ContinuousOn w V := hw.continuousOn
    have hFc : ContinuousOn (fun y : R2 => ((h (‖y‖ ^ 2) : ℝ) : ℂ) * w (x - y)) (Metric.closedBall 0 δ) := by
      refine (Complex.continuous_ofReal.comp (hcont.comp (continuous_norm.pow 2))).continuousOn.mul ?_
      refine hwc.comp (continuous_const.sub continuous_id).continuousOn fun y hy => hxV ?_
      rw [Metric.mem_closedBall, dist_zero_right] at hy
      rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hy
    rw [polar_fubini _ δ hδ hFc (fun y hy => by simp [hzn y hy]), hc, ← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs0 : (0 : ℝ) < s := hs
    simp only [norm_pt_polar, abs_of_pos hs0, sq_abs]
    by_cases hsd : s < δ
    · have e1 : ∀ θ : ℝ, (s : ℂ) * (((h (s ^ 2) : ℝ) : ℂ) * w (x - pt (s * Real.cos θ) (s * Real.sin θ))) =
          ((s * h (s ^ 2) : ℝ) : ℂ) * w (x + pt (s * Real.cos (θ + Real.pi)) (s * Real.sin (θ + Real.pi))) := by
        intro θ
        have : x - pt (s * Real.cos θ) (s * Real.sin θ) =
            x + pt (s * Real.cos (θ + Real.pi)) (s * Real.sin (θ + Real.pi)) := by
          rw [Real.cos_add_pi, Real.sin_add_pi]
          ext i; fin_cases i <;> simp [pt] <;> ring
        rw [this]; push_cast; ring
      simp_rw [e1]
      rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        intervalIntegral.integral_comp_add_right
          (fun θ => w (x + pt (s * Real.cos θ) (s * Real.sin θ))) Real.pi]
      rw [show -Real.pi + Real.pi = 0 by ring, show Real.pi + Real.pi = 2 * Real.pi by ring,
        hJ V w hV hw hH x s hs0.le ((Metric.closedBall_subset_closedBall hsd.le).trans hxV)]
      push_cast; ring
    · have h0 : h (s ^ 2) = 0 := hz s (by rw [abs_of_pos hs0]; exact not_lt.mp hsd)
      simp [h0]
