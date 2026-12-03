-- Prove2me | solution 1 for RoughSurfaceScattering.tsp_dipole_derivative
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T06:39:31.983248+00:00
-- url     : https://prove2.me/submissions/ea339ab7-76e5-47cc-9d4a-b33784aa83d4
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_98.hex_93.Thm_RoughSurfaceScattering_halfplane_dprc_of_sommerfeld
import Theorems.hex_d4.hex_02.Thm_RoughSurfaceScattering_phi_decay
import Theorems.hex_69.hex_fc.Thm_RoughSurfaceScattering_phi_helmholtz
import Theorems.hex_d2.hex_d7.Thm_RoughSurfaceScattering_phi_sommerfeld
import Theorems.hex_34.hex_66.Thm_RoughSurfaceScattering_tsp_local_stability_upper
import Theorems.hex_a6.hex_2b.Thm_RoughSurfaceScattering_incData_point_diffquot

open MeasureTheory Filter Topology InnerProductSpace
open MeasureTheory Filter Topology InnerProductSpace Set
open MeasureTheory Filter Topology Set
open MeasureTheory Metric Filter Topology
open MeasureTheory Metric Filter Topology InnerProductSpace
open RoughSurfaceScattering



noncomputable def Lam (w : R2) : ℝ := ‖w‖ ^ 2 * Real.log (‖w‖ ^ 2)

noncomputable def Lam' (w : R2) : R2 →L[ℝ] ℝ :=
  (Real.log (‖w‖ ^ 2) + 1) • (2 • innerSL ℝ w)

lemma Lam_eq (w : R2) : Lam w = ‖w‖ * (2 * (‖w‖ * Real.log ‖w‖)) := by
  rw [Lam, Real.log_pow]; push_cast; ring

lemma norm_Lam' (w : R2) : ‖Lam' w‖ = 2 * |2 * (‖w‖ * Real.log ‖w‖) + ‖w‖| := by
  rw [Lam', two_nsmul, ← two_smul ℝ, norm_smul, norm_smul, innerSL_apply_norm,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_two, Real.log_pow]
  rw [show |(↑(2:ℕ) * Real.log ‖w‖ + 1)| * (2 * ‖w‖) = 2 * (|(↑(2:ℕ) * Real.log ‖w‖ + 1)| * ‖w‖)
    by ring, ← abs_of_nonneg (norm_nonneg w), ← abs_mul, abs_of_nonneg (norm_nonneg w)]
  push_cast; ring_nf

lemma tendsto_mul_log_norm :
    Tendsto (fun w : R2 => ‖w‖ * Real.log ‖w‖) (𝓝 0) (𝓝 0) := by
  have h := (Real.continuous_mul_log.comp continuous_norm).tendsto (0 : R2)
  simpa [Function.comp_def] using h

lemma Lam_hasFDerivAt (w : R2) : HasFDerivAt Lam (Lam' w) w := by
  by_cases hw : w = 0
  · subst hw
    have h0 : Lam' 0 = 0 := by simp [Lam']
    rw [h0, hasFDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, sub_zero]
    have hL0 : Lam 0 = 0 := by simp [Lam]
    rw [hL0]
    simp only [sub_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have := tendsto_mul_log_norm.eventually (Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < c / 2))
    filter_upwards [this] with h hh
    rw [Real.dist_eq, sub_zero] at hh
    simp only [ContinuousLinearMap.zero_apply, sub_zero]
    rw [Lam_eq, Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg h), abs_mul, abs_two]
    nlinarith [norm_nonneg h]
  · have hN : ‖w‖ ^ 2 ≠ 0 := by positivity
    have := (Real.hasDerivAt_mul_log hN).comp_hasFDerivAt w (hasStrictFDerivAt_norm_sq w).hasFDerivAt
    exact this

lemma Lam'_continuous : Continuous Lam' := by
  rw [continuous_iff_continuousAt]
  intro w
  by_cases hw : w = 0
  · subst hw
    have h0 : Lam' 0 = 0 := by simp [Lam']
    rw [ContinuousAt, h0]
    refine squeeze_zero_norm (fun w => (norm_Lam' w).le) ?_
    have : Tendsto (fun w : R2 => 2 * |2 * (‖w‖ * Real.log ‖w‖) + ‖w‖|) (𝓝 0) (𝓝 (2 * |2 * 0 + ‖(0:R2)‖|)) :=
      ((tendsto_mul_log_norm.const_mul 2).add (continuous_norm.tendsto 0)).abs.const_mul 2
    simpa using this
  · have hN : ‖w‖ ^ 2 ≠ 0 := by positivity
    unfold Lam'
    refine ContinuousAt.smul (f := fun w : R2 => Real.log (‖w‖ ^ 2) + 1) ?_ ((innerSL ℝ (E := R2)).continuous.const_smul (2:ℕ)).continuousAt
    exact ((Real.continuousAt_log hN).comp (f := fun w : R2 => ‖w‖ ^ 2) (by fun_prop)).add continuousAt_const

lemma Lam_contDiff : ContDiff ℝ 1 Lam :=
  contDiff_one_iff_hasFDerivAt.mpr ⟨Lam', Lam'_continuous, Lam_hasFDerivAt⟩


lemma two_innerSL_norm (w : R2) : ‖2 • innerSL ℝ w‖ = 2 * ‖w‖ := by
  rw [two_nsmul, ← two_smul ℝ, norm_smul, Real.norm_two, innerSL_apply_norm]

lemma Lam'_hasFDerivAt (w : R2) (hw : w ≠ 0) :
    ∃ D : R2 →L[ℝ] R2 →L[ℝ] ℝ, HasFDerivAt Lam' D w ∧
      ‖D‖ ≤ 2 * |Real.log (‖w‖ ^ 2) + 1| + 4 := by
  have hN : ‖w‖ ^ 2 ≠ 0 := by positivity
  have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have h1 := (Real.hasDerivAt_log hN).comp_hasFDerivAt w (hasStrictFDerivAt_norm_sq w).hasFDerivAt
  have hc : HasFDerivAt (fun z : R2 => Real.log (‖z‖ ^ 2) + 1)
      ((‖w‖ ^ 2)⁻¹ • (2 • innerSL ℝ w)) w := h1.add_const 1
  have hT : HasFDerivAt (fun z : R2 => 2 • innerSL ℝ z) (2 • innerSL ℝ (E := R2)) w :=
    (innerSL ℝ (E := R2)).hasFDerivAt.const_smul 2
  have hD := hc.smul hT
  refine ⟨_, hD, ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun u v => ?_
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat, ContinuousLinearMap.coe_smul', Pi.smul_apply]
  have h1 := abs_real_inner_le_norm u v
  have h2 := abs_real_inner_le_norm w u
  have h3 := abs_real_inner_le_norm w v
  have hNpos : 0 < ‖w‖ ^ 2 := by positivity
  rw [Real.norm_eq_abs]
  calc _ ≤ |Real.log (‖w‖ ^ 2) + 1| * (2 * |inner ℝ u v|) +
        (‖w‖ ^ 2)⁻¹ * (2 * |inner ℝ w u|) * (2 * |inner ℝ w v|) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hNpos), abs_two]
        have e : ((innerSL ℝ) u) v = inner ℝ u v := rfl
        rw [e, abs_mul (2:ℝ) (inner ℝ w v), abs_two]
    _ ≤ |Real.log (‖w‖ ^ 2) + 1| * (2 * (‖u‖ * ‖v‖)) +
        (‖w‖ ^ 2)⁻¹ * (2 * (‖w‖ * ‖u‖)) * (2 * (‖w‖ * ‖v‖)) := by gcongr
    _ = (2 * |Real.log (‖w‖ ^ 2) + 1| + 4) * ‖u‖ * ‖v‖ := by
        field_simp
        ring

/-- second derivative of `Q * Lam` away from the origin -/
lemma QLam_second (Q : R2 → ℝ) (hQ : ContDiff ℝ 2 Q) (w : R2) (hw : w ≠ 0) :
    ∃ D : R2 →L[ℝ] R2 →L[ℝ] ℝ, HasFDerivAt (fderiv ℝ (fun z => Q z * Lam z)) D w ∧
      ‖D‖ ≤ |Q w| * (2 * |Real.log (‖w‖ ^ 2) + 1| + 4) +
        2 * ‖fderiv ℝ Q w‖ * ‖Lam' w‖ + |Lam w| * ‖fderiv ℝ (fderiv ℝ Q) w‖ := by
  have hQd : Differentiable ℝ Q := hQ.differentiable (by norm_num)
  have hQ1 : ContDiff ℝ 1 (fderiv ℝ Q) := hQ.fderiv_right (by norm_num)
  have hQ1d : Differentiable ℝ (fderiv ℝ Q) := hQ1.differentiable (by norm_num)
  have hfd : fderiv ℝ (fun z => Q z * Lam z) = fun z => Q z • Lam' z + Lam z • fderiv ℝ Q z := by
    funext z
    exact ((hQd z).hasFDerivAt.mul (Lam_hasFDerivAt z)).fderiv
  obtain ⟨DL, hDL, hDLb⟩ := Lam'_hasFDerivAt w hw
  rw [hfd]
  have hD := ((hQd w).hasFDerivAt.smul hDL).add ((Lam_hasFDerivAt w).smul (hQ1d w).hasFDerivAt)
  refine ⟨_, hD, ?_⟩
  have hb := hDLb
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun u v => ?_
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  have a1 := DL.le_opNorm₂ u v
  have a2 := (fderiv ℝ Q w).le_opNorm u
  have a3 := (Lam' w).le_opNorm v
  have a4 := (fderiv ℝ (fderiv ℝ Q) w).le_opNorm₂ u v
  have a5 := (Lam' w).le_opNorm u
  have a6 := (fderiv ℝ Q w).le_opNorm v
  rw [Real.norm_eq_abs] at *
  have hu := norm_nonneg u
  have hv := norm_nonneg v
  have hQ0 := abs_nonneg (Q w)
  have hL0 := abs_nonneg (Lam w)
  have hn1 := norm_nonneg (fderiv ℝ Q w)
  have hn2 := norm_nonneg (Lam' w)
  have hn3 := norm_nonneg (fderiv ℝ (fderiv ℝ Q) w)
  have hn4 := norm_nonneg DL
  calc _ ≤ |Q w| * |DL u v| + |fderiv ℝ Q w u| * |Lam' w v| +
        (|Lam w| * |fderiv ℝ (fderiv ℝ Q) w u v| + |Lam' w u| * |fderiv ℝ Q w v|) := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_)
          ((abs_add_le _ _).trans ?_)) <;> rw [abs_mul, abs_mul]
    _ ≤ |Q w| * ((2 * |Real.log (‖w‖ ^ 2) + 1| + 4) * ‖u‖ * ‖v‖) +
        (‖fderiv ℝ Q w‖ * ‖u‖) * (‖Lam' w‖ * ‖v‖) +
        (|Lam w| * (‖fderiv ℝ (fderiv ℝ Q) w‖ * ‖u‖ * ‖v‖) +
          (‖Lam' w‖ * ‖u‖) * (‖fderiv ℝ Q w‖ * ‖v‖)) := by
        gcongr
        exact a1.trans (by gcongr)
    _ = _ := by ring


lemma integrableOn_norm_sub_inv (y : R2) :
    IntegrableOn (fun x : R2 => ‖x - y‖ ^ (-1 : ℝ)) (ball y 1) := by
  have hg : IntegrableOn (fun w : R2 => ‖w‖ ^ (-1 : ℝ)) (ball 0 1) := by
    refine integrableOn_ball_of_norm_le_rpow (μ := volume) (C := 1) (α := 1)
      (by simp [finrank_euclideanSpace]) (by simp [finrank_euclideanSpace])
      (Eventually.of_forall fun w => ?_) ?_
    · rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    · exact (continuous_norm.measurable.pow_const _).aestronglyMeasurable
  have h1 := ((integrable_indicator_iff measurableSet_ball).mpr hg).comp_sub_right y
  rw [← integrable_indicator_iff measurableSet_ball]
  have e : (ball y 1).indicator (fun x : R2 => ‖x - y‖ ^ (-1 : ℝ)) =
      fun t => (ball 0 1).indicator (fun w : R2 => ‖w‖ ^ (-1 : ℝ)) (t - y) := by
    funext x
    simp only [Set.indicator, mem_ball, dist_eq_norm, sub_zero]
  rw [e]; exact h1

lemma memLp_log_bound (y : R2) (f : R2 → ℂ) (K : ℝ) (p : ENNReal) (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    (hf : AEStronglyMeasurable f (volume.restrict (ball y 1)))
    (hb : ∀ x ∈ ball y 1, x ≠ y → ‖f x‖ ≤ K * (1 + |Real.log ‖x - y‖|)) :
    MemLp f p (volume.restrict (ball y 1)) := by
  set P := p.toReal with hPdef
  have hP : 1 ≤ P := by
    have := ENNReal.toReal_mono hp hp1
    simpa using this
  have hP0 : 0 < P := by linarith
  have hp0 : p ≠ 0 := by
    intro h; rw [h] at hp1; simp at hp1
  rw [← integrable_norm_rpow_iff hf hp0 hp]
  set M := (|K| * (1 + P)) ^ P
  refine Integrable.mono' ((integrableOn_norm_sub_inv y).const_mul M)
    (hf.norm.aemeasurable.pow_const P).aestronglyMeasurable ?_
  have hne : ∀ᵐ x ∂(volume.restrict (ball y 1)), x ≠ y := by
    refine ae_restrict_of_ae ?_
    rw [ae_iff]; simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton]
    exact measure_singleton y
  filter_upwards [hne, ae_restrict_mem measurableSet_ball] with x hxy hx
  set r := ‖x - y‖ with hr
  have hr0 : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hr1 : r < 1 := by rw [mem_ball, dist_eq_norm] at hx; exact hx
  have hl := Real.abs_log_mul_self_rpow_lt r (1 / P) hr0 hr1.le (by positivity)
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr0 _), one_div_one_div] at hl
  have hinv : r ^ (1 / P) * r ^ (-1 / P) = 1 := by
    rw [← Real.rpow_add hr0]; ring_nf; exact Real.rpow_zero r
  have hpos' : 0 < r ^ (-1 / P) := Real.rpow_pos_of_pos hr0 _
  have hlog : |Real.log r| ≤ P * r ^ (-1 / P) := by
    have := mul_lt_mul_of_pos_right hl hpos'
    rw [mul_assoc, hinv, mul_one] at this
    exact this.le
  have hone : 1 ≤ r ^ (-1 / P) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr0 hr1.le (by
      rw [neg_div]; exact neg_nonpos.mpr (by positivity))
  have hfx : ‖f x‖ ≤ |K| * (1 + P) * r ^ (-1 / P) := by
    calc ‖f x‖ ≤ K * (1 + |Real.log r|) := hb x hx hxy
      _ ≤ |K| * (1 + |Real.log r|) := by
          gcongr
          exact le_abs_self K
      _ ≤ |K| * (r ^ (-1 / P) + P * r ^ (-1 / P)) := by gcongr
      _ = _ := by ring
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc ‖f x‖ ^ P ≤ (|K| * (1 + P) * r ^ (-1 / P)) ^ P :=
        Real.rpow_le_rpow (norm_nonneg _) hfx hP0.le
    _ = M * r ^ (-1 : ℝ) := by
        rw [Real.mul_rpow (by positivity) hpos'.le, ← Real.rpow_mul hr0.le]
        congr 2
        field_simp


lemma contDiff_powerSeries (c : ℕ → ℝ)
    (hc : ∀ r : ℝ, 0 ≤ r → Summable fun n => |c n| * r ^ n) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun t : ℝ => ∑' n, c n * t ^ n) := by
  set p := FormalMultilinearSeries.ofScalars ℝ c
  have hrad : p.radius = ⊤ := by
    refine p.radius_eq_top_of_summable_norm fun r => ?_
    refine ((hc r r.2)).congr fun n => ?_
    rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs]
  have hps := p.hasFPowerSeriesOnBall (by rw [hrad]; exact ENNReal.zero_lt_top)
  have han : AnalyticOnNhd ℝ p.sum Set.univ := by
    intro y _
    exact hps.analyticAt_of_mem (by rw [hrad]; simp)
  have hsum : p.sum = fun t : ℝ => ∑' n, c n * t ^ n := by
    funext t
    simp only [FormalMultilinearSeries.sum, p, FormalMultilinearSeries.ofScalars_apply_eq,
      smul_eq_mul]
  rw [← hsum]
  exact han.contDiff
lemma harmonic_le_self (n : ℕ) : (harmonic n : ℝ) ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [harmonic_succ]
    push_cast
    have : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
    linarith

lemma harmonic_nonneg' (n : ℕ) : (0 : ℝ) ≤ harmonic n := by
  unfold harmonic
  push_cast
  exact Finset.sum_nonneg fun i _ => by positivity

/-- Coefficients of `J₀(x) = P_J((x/2)²)`. -/
noncomputable def cJ (m : ℕ) : ℝ := (-1 : ℝ) ^ m / ((m.factorial : ℝ) ^ 2)

/-- Coefficients of the series part of `Y₀`: `∑ (-1)^m H_{m+1} (x/2)^{2(m+1)}/((m+1)!)² =
t · P_S(t)` with `t = (x/2)²`. -/
noncomputable def cS (m : ℕ) : ℝ :=
  (-1 : ℝ) ^ m * (harmonic (m + 1) : ℝ) / (((m + 1).factorial : ℝ) ^ 2)

noncomputable def PJ (t : ℝ) : ℝ := ∑' m, cJ m * t ^ m
noncomputable def PS (t : ℝ) : ℝ := ∑' m, cS m * t ^ m

lemma fact_sq_ge (m : ℕ) : (m.factorial : ℝ) ≤ (m.factorial : ℝ) ^ 2 := by
  have h1 : (1 : ℝ) ≤ m.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr m.factorial_ne_zero
  nlinarith

lemma contDiff_PJ {n : WithTop ℕ∞} : ContDiff ℝ n PJ := by
  refine contDiff_powerSeries cJ (fun r hr => ?_)
  refine (Real.summable_pow_div_factorial r).of_nonneg_of_le (fun n => by positivity) fun n => ?_
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [cJ, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity),
    div_mul_eq_mul_div, one_mul]
  exact div_le_div_of_nonneg_left (by positivity) hf (fact_sq_ge n)

lemma contDiff_PS {n : WithTop ℕ∞} : ContDiff ℝ n PS := by
  refine contDiff_powerSeries cS (fun r hr => ?_)
  refine (Real.summable_pow_div_factorial r).of_nonneg_of_le (fun n => by positivity) fun n => ?_
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hH := harmonic_le_self (n + 1)
  have hH0 := harmonic_nonneg' (n + 1)
  have hfs : ((n + 1).factorial : ℝ) = (n + 1) * n.factorial := by
    push_cast [Nat.factorial_succ]; ring
  rw [cS, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hH0,
    abs_of_pos (by positivity), hfs]
  have hn1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
  push_cast at hH hn1 ⊢
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hf]
  have h1 : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr n.factorial_ne_zero
  have hr0 : 0 ≤ r ^ n := by positivity
  have ha : (harmonic (n + 1) : ℝ) * n.factorial ≤ (n + 1) * n.factorial :=
    mul_le_mul_of_nonneg_right hH (by positivity)
  have hx1 : (1 : ℝ) ≤ (n + 1) * n.factorial := by nlinarith
  have hb : ((n : ℝ) + 1) * n.factorial ≤ ((n + 1) * n.factorial) ^ 2 := by nlinarith
  have : (harmonic (n + 1) : ℝ) * n.factorial ≤ ((n + 1) * n.factorial) ^ 2 := ha.trans hb
  nlinarith

lemma besselJ0_eq (x : ℝ) : besselJ0 x = PJ ((x / 2) ^ 2) := by
  unfold besselJ0 PJ cJ
  congr 1; funext m
  rw [← pow_mul]; ring

lemma besselY0_eq (x : ℝ) :
    besselY0 x = 2 / Real.pi * (Real.log (x / 2) + Real.eulerMascheroniConstant) *
      PJ ((x / 2) ^ 2) + 2 / Real.pi * ((x / 2) ^ 2 * PS ((x / 2) ^ 2)) := by
  unfold besselY0
  rw [besselJ0_eq]
  congr 2
  unfold PS cS
  rw [← tsum_mul_left]
  congr 1; funext m
  rw [← pow_mul, pow_succ]; ring

/-- `t = (k|y|/2)²`. -/
noncomputable def tq (k : ℝ) (y : R2) : ℝ := (k * ‖y‖ / 2) ^ 2

/-- Smooth factor in front of the logarithmic singularity: `a(y) = J₀(k|y|)`. -/
noncomputable def aF (k : ℝ) (y : R2) : ℂ := (PJ (tq k y) : ℂ)

/-- Smooth remainder `b(y)` of `Φ_k`. -/
noncomputable def bF (k : ℝ) (y : R2) : ℂ :=
  (Complex.I / 4 - (((Real.log (k / 2) + Real.eulerMascheroniConstant) / (2 * Real.pi) : ℝ) : ℂ)) *
    (PJ (tq k y) : ℂ) - (((1 / (2 * Real.pi)) * (tq k y * PS (tq k y)) : ℝ) : ℂ)

lemma contDiff_tq (k : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (tq k) := by
  have : tq k = fun y : R2 => (k ^ 2 / 4) * ‖y‖ ^ 2 := by
    funext y; unfold tq; ring
  rw [this]
  exact contDiff_const.mul (contDiff_norm_sq ℝ)

lemma contDiff_bF (k : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (bF k) := by
  have h1 : ContDiff ℝ n (fun y : R2 => (PJ (tq k y) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_PJ.comp (contDiff_tq k))
  have h2 : ContDiff ℝ n (fun y : R2 =>
      (((1 / (2 * Real.pi)) * (tq k y * PS (tq k y)) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul ((contDiff_tq k).mul (contDiff_PS.comp (contDiff_tq k))))
  exact (contDiff_const.mul h1).sub h2

lemma aF_zero (k : ℝ) : aF k 0 = 1 := by
  simp only [aF, tq, norm_zero, mul_zero, zero_div]
  norm_num [PJ, cJ]
  rw [tsum_eq_single 0]
  · simp
  · intro m hm; simp [zero_pow hm]

/-- `Φ_k(x,z) = a(x-z) Φ₀(x,z) + b(x-z)` away from the source point. -/
lemma phi_decomp (k : ℝ) (hk : 0 < k) (x z : R2) (hx : x ≠ z) :
    Phi k x z = aF k (x - z) * Phi 0 x z + bF k (x - z) := by
  have hr : 0 < ‖x - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hlog : Real.log (k * ‖x - z‖ / 2) = Real.log ‖x - z‖ + Real.log (k / 2) := by
    rw [show k * ‖x - z‖ / 2 = ‖x - z‖ * (k / 2) by ring,
      Real.log_mul hr.ne' (by positivity)]
  have hlog2 : Real.log (1 / ‖x - z‖) = -Real.log ‖x - z‖ := by rw [one_div, Real.log_inv]
  simp only [Phi, hk.ne', if_false, if_true, hankel01, aF, bF, tq]
  rw [besselJ0_eq, besselY0_eq, hlog, hlog2]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring


lemma abs_cJ_le (m : ℕ) : |cJ m| ≤ 1 / (m.factorial : ℝ) := by
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  rw [cJ, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity)]
  exact div_le_div_of_nonneg_left (by positivity) hf (fact_sq_ge m)

lemma summable_cJ (x : ℝ) : Summable fun m => cJ m * x ^ m := by
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial |x|) fun m => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, div_eq_mul_one_div, mul_comm (|x| ^ m)]
  exact mul_le_mul_of_nonneg_right (abs_cJ_le m) (by positivity)

noncomputable def dJ (A B : ℝ) (m : ℕ) : ℝ := cJ (m + 1) * (A ^ (m + 1) - B ^ (m + 1))

noncomputable def qJ (A B : ℝ) (t : ℝ) : ℝ := ∑' m, dJ A B m * t ^ m

lemma contDiff_qJ (A B : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (qJ A B) := by
  refine contDiff_powerSeries (dJ A B) (fun r hr => ?_)
  have hs := ((Real.summable_pow_div_factorial (|A| * r)).mul_left |A|).add
    ((Real.summable_pow_div_factorial (|B| * r)).mul_left |B|)
  refine hs.of_nonneg_of_le (fun m => by positivity) fun m => ?_
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  have h1 : |cJ (m + 1)| ≤ 1 / (m.factorial : ℝ) := by
    refine (abs_cJ_le (m + 1)).trans ?_
    exact div_le_div_of_nonneg_left (by norm_num) hf (by exact_mod_cast Nat.factorial_le (by omega))
  have h2 : |A ^ (m + 1) - B ^ (m + 1)| ≤ |A| * |A| ^ m + |B| * |B| ^ m := by
    refine (abs_sub _ _).trans ?_
    rw [abs_pow, abs_pow, pow_succ', pow_succ']
  calc |dJ A B m| * r ^ m ≤ (1 / (m.factorial : ℝ)) * (|A| * |A| ^ m + |B| * |B| ^ m) * r ^ m := by
        rw [dJ, abs_mul]; gcongr
    _ = _ := by rw [mul_pow, mul_pow]; field_simp

lemma PJ_sub (A B t : ℝ) : PJ (A * t) - PJ (B * t) = t * qJ A B t := by
  unfold PJ qJ
  rw [← (summable_cJ (A * t)).tsum_sub (summable_cJ (B * t))]
  have hs : Summable fun m => cJ m * (A * t) ^ m - cJ m * (B * t) ^ m :=
    (summable_cJ (A * t)).sub (summable_cJ (B * t))
  rw [hs.tsum_eq_zero_add, ← tsum_mul_left]
  simp only [pow_zero, sub_self, zero_add]
  congr 1; funext m
  rw [dJ]; ring

noncomputable def bG (k : ℝ) (w : R2) : ℂ := if k = 0 then 0 else bF k w

lemma contDiff_bG (k : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (bG k) := by
  unfold bG
  by_cases hk : k = 0
  · simp only [hk, if_true]; exact contDiff_const
  · simp only [hk, if_false]; exact contDiff_bF k

lemma aF_eq (k : ℝ) (w : R2) : aF k w = (PJ (k ^ 2 / 4 * ‖w‖ ^ 2) : ℂ) := by
  unfold aF tq; congr 2; ring

lemma phi0_eq (x z : R2) :
    Phi 0 x z = ((-(1 / (4 * Real.pi)) * Real.log (‖x - z‖ ^ 2) : ℝ) : ℂ) := by
  simp only [Phi, if_true]
  congr 1
  rw [Real.log_pow, one_div, one_div, Real.log_inv]; push_cast; field_simp; ring

lemma phi_decomp' (k : ℝ) (hk : 0 ≤ k) (x z : R2) (hx : x ≠ z) :
    Phi k x z = aF k (x - z) * Phi 0 x z + bG k (x - z) := by
  rcases hk.lt_or_eq with hk | hk
  · rw [phi_decomp k hk x z hx]; simp [bG, hk.ne']
  · subst hk
    have : aF 0 (x - z) = 1 := by
      rw [aF_eq, ← aF_zero 0, aF_eq]; simp
    simp [this, bG]

lemma phi_diff_eq (k k1 : ℝ) (hk : 0 ≤ k) (hk1 : 0 ≤ k1) (x y : R2) (hx : x ≠ y) :
    Phi k1 x y - Phi k x y =
      ((-(1 / (4 * Real.pi)) * (qJ (k1 ^ 2 / 4) (k ^ 2 / 4) (‖x - y‖ ^ 2) * Lam (x - y)) : ℝ) : ℂ) +
        (bG k1 (x - y) - bG k (x - y)) := by
  rw [phi_decomp' k1 hk1 x y hx, phi_decomp' k hk x y hx, aF_eq, aF_eq, phi0_eq]
  have key := PJ_sub (k1 ^ 2 / 4) (k ^ 2 / 4) (‖x - y‖ ^ 2)
  have keyC : (PJ (k1 ^ 2 / 4 * ‖x - y‖ ^ 2) : ℂ) - (PJ (k ^ 2 / 4 * ‖x - y‖ ^ 2) : ℂ) =
      ((‖x - y‖ ^ 2 * qJ (k1 ^ 2 / 4) (k ^ 2 / 4) (‖x - y‖ ^ 2) : ℝ) : ℂ) := by
    rw [← key]; push_cast; ring
  unfold Lam
  push_cast
  push_cast at keyC
  linear_combination (-(1 / (4 * (Real.pi : ℂ))) * (Real.log (‖x - y‖ ^ 2) : ℂ)) * keyC


noncomputable def Pser (c : ℕ → ℝ) (s : ℝ) : ℝ := ∑' m, c m * s ^ m

def Entire (c : ℕ → ℝ) : Prop := ∀ r : ℝ, 0 ≤ r → Summable fun m => |c m| * r ^ m

def Dco (c : ℕ → ℝ) (m : ℕ) : ℝ := ((m : ℝ) + 1) * c (m + 1)

def Sh (c : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => c m

lemma Entire.summable {c : ℕ → ℝ} (hc : Entire c) (s : ℝ) : Summable fun m => c m * s ^ m :=
  Summable.of_norm_bounded (hc |s| (abs_nonneg _)) fun m => by
    rw [Real.norm_eq_abs, abs_mul, abs_pow]

lemma Entire.dco {c : ℕ → ℝ} (hc : Entire c) : Entire (Dco c) := by
  intro r hr
  have h := (summable_nat_add_iff 1).mpr (hc (2 * (r + 1)) (by positivity))
  refine h.of_nonneg_of_le (fun m => by positivity) fun m => ?_
  simp only [_root_.Dco]
  rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (m : ℝ) + 1)]
  have h1 : ((m : ℝ) + 1) ≤ 2 ^ (m + 1) := by
    have := Nat.lt_two_pow_self (n := m + 1)
    exact_mod_cast this.le
  have h2 : r ^ m ≤ (r + 1) ^ (m + 1) :=
    (pow_le_pow_left₀ hr (by linarith) m).trans (pow_le_pow_right₀ (by linarith) (by omega))
  calc ((m : ℝ) + 1) * |c (m + 1)| * r ^ m = |c (m + 1)| * (((m : ℝ) + 1) * r ^ m) := by ring
    _ ≤ |c (m + 1)| * (2 ^ (m + 1) * (r + 1) ^ (m + 1)) := by gcongr
    _ = |c (m + 1)| * (2 * (r + 1)) ^ (m + 1) := by rw [mul_pow]

lemma Entire.sh {c : ℕ → ℝ} (hc : Entire c) : Entire (Sh c) := by
  intro r hr
  rw [← summable_nat_add_iff 1]
  refine ((hc r hr).mul_left r).congr fun m => ?_
  simp only [_root_.Sh, pow_succ]; ring

lemma mul_Pser {c : ℕ → ℝ} (hc : Entire c) (s : ℝ) : s * Pser c s = Pser (Sh c) s := by
  unfold Pser
  rw [(hc.sh.summable s).tsum_eq_zero_add, ← tsum_mul_left]
  simp only [Sh, zero_mul, zero_add]
  congr 1; funext m; ring

lemma hasDerivAt_Pser {c : ℕ → ℝ} (hc : Entire c) (s : ℝ) :
    HasDerivAt (Pser c) (Pser (Dco c) s) s := by
  set R := |s| + 1
  have hR : 0 < R := by positivity
  have hsum : Summable fun m => |c m| * ((m : ℝ) * R ^ (m - 1)) := by
    rw [← summable_nat_add_iff 1]
    refine (hc.dco R hR.le).congr fun m => ?_
    simp only [Dco, Nat.add_sub_cancel]
    rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (m : ℝ) + 1)]
    push_cast; ring
  have h := hasDerivAt_tsum_of_isPreconnected (g := fun m y => c m * y ^ m)
    (g' := fun m y => c m * ((m : ℝ) * y ^ (m - 1))) hsum isOpen_ball (convex_ball 0 R).isPreconnected
    (fun m y _ => (hasDerivAt_pow m y).const_mul (c m))
    (fun m y hy => by
      rw [mem_ball, dist_zero_right] at hy
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
      gcongr
      exact hy.le)
    (mem_ball_self hR) (hc.summable 0)
    (by rw [mem_ball, dist_zero_right, Real.norm_eq_abs]; linarith)
  have hs' : Summable fun m => c m * ((m : ℝ) * s ^ (m - 1)) := by
    rw [← summable_nat_add_iff 1]
    refine ((hc.dco).summable s).congr fun m => ?_
    simp only [Dco, Nat.add_sub_cancel]; push_cast; ring
  have e : (∑' m, c m * ((m : ℝ) * s ^ (m - 1))) = Pser (Dco c) s := by
    rw [hs'.tsum_eq_zero_add]
    simp only [Pser, Dco, Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel]
    congr 1; funext m; push_cast; ring
  rw [← e]; exact h

lemma entire_of_le (c : ℕ → ℝ) (h : ∀ m, |c m| ≤ 1 / (m.factorial : ℝ)) : Entire c := by
  intro r hr
  refine (Real.summable_pow_div_factorial r).of_nonneg_of_le (fun m => by positivity) fun m => ?_
  calc |c m| * r ^ m ≤ 1 / (m.factorial : ℝ) * r ^ m := by gcongr; exact h m
    _ = r ^ m / m.factorial := by ring

lemma entire_cJ : Entire cJ := entire_of_le cJ abs_cJ_le

lemma entire_cS : Entire cS := by
  refine entire_of_le cS fun m => ?_
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  have hH := harmonic_le_self (m + 1)
  have hH0 := harmonic_nonneg' (m + 1)
  have hfs : ((m + 1).factorial : ℝ) = (m + 1) * m.factorial := by
    push_cast [Nat.factorial_succ]; ring
  rw [cS, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hH0,
    abs_of_pos (by positivity), hfs]
  push_cast at hH
  have h1 : (1 : ℝ) ≤ m.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr m.factorial_ne_zero
  rw [div_le_div_iff₀ (by positivity) hf]
  have : (harmonic (m + 1) : ℝ) * m.factorial ≤ ((m : ℝ) + 1) * m.factorial :=
    mul_le_mul_of_nonneg_right hH (by positivity)
  have hX : (1 : ℝ) ≤ ((m : ℝ) + 1) * m.factorial := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hX (by linarith : (0:ℝ) ≤ ((m : ℝ) + 1) * m.factorial)]

/-- Bessel ODE for `P_J`: `(s P_J')' = -P_J`. -/
lemma coeff_J (m : ℕ) : Dco (Sh (Dco cJ)) m = -cJ m := by
  simp only [Dco, Sh, cJ]
  have hfs : ((m + 1).factorial : ℝ) = (m + 1) * m.factorial := by
    push_cast [Nat.factorial_succ]; ring
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  push_cast
  rw [hfs, pow_succ]
  field_simp

/-- the `Y₀` series part: `(s Q')' + Q = -P_J'` with `Q = Sh cS` -/
lemma coeff_S (m : ℕ) : Dco (Sh (Dco (Sh cS))) m = -(Sh cS m) - Dco cJ m := by
  cases m with
  | zero =>
    simp [Dco, Sh, cS, cJ, harmonic]
  | succ n =>
    simp only [Dco, Sh, cS, cJ]
    have hf1 : ((n + 1 + 1).factorial : ℝ) = (n + 2) * (n + 1).factorial := by
      push_cast [Nat.factorial_succ]; ring
    have hf : (0 : ℝ) < (n + 1).factorial := by exact_mod_cast (n + 1).factorial_pos
    have hH : (harmonic (n + 1 + 1) : ℝ) = harmonic (n + 1) + 1 / ((n : ℝ) + 2) := by
      rw [harmonic_succ]; push_cast; ring
    rw [hH, hf1]
    push_cast
    field_simp
    ring


/-- `Δ (G ∘ |· - z|²) = 4 (t G'(t))'` at `t = |x - z|²`. -/
lemma lap_radial (G G1 : ℝ → ℝ) (z x : R2) (d : ℝ)
    (hG : ∀ᶠ t in 𝓝 (‖x - z‖ ^ 2), HasDerivAt G (G1 t) t)
    (hG1 : DifferentiableAt ℝ G1 (‖x - z‖ ^ 2))
    (hd : HasDerivAt (fun t => t * G1 t) d (‖x - z‖ ^ 2)) :
    Laplacian.laplacian (fun y : R2 => G (‖y - z‖ ^ 2)) x = 4 * d := by
  set N : R2 → ℝ := fun y => ‖y - z‖ ^ 2 with hNdef
  have hN : ∀ y, HasFDerivAt N (2 • innerSL ℝ (y - z)) y := fun y =>
    (((hasFDerivAt_id y).sub_const z).norm_sq).congr_fderiv (by ext v; simp)
  set g2 := deriv G1 (N x)
  have hg2 : HasDerivAt G1 g2 (N x) := hG1.hasDerivAt
  have hd' : d = G1 (N x) + N x * g2 := by
    have := (hasDerivAt_id (N x)).mul hg2
    simp only [id, one_mul] at this
    exact hd.unique this
  set T : R2 → (R2 →L[ℝ] ℝ) := fun y => G1 (N y) • (2 • innerSL ℝ (y - z)) with hT
  have hev : ∀ᶠ y in 𝓝 x, HasDerivAt G (G1 (N y)) (N y) :=
    ((hN x).continuousAt.eventually hG)
  have hfd : fderiv ℝ (fun y => G (N y)) =ᶠ[𝓝 x] T := by
    filter_upwards [hev] with y hy
    exact (hy.comp_hasFDerivAt y (hN y)).fderiv
  have hc : HasFDerivAt (fun y => G1 (N y)) (g2 • (2 • innerSL ℝ (x - z))) x :=
    hg2.comp_hasFDerivAt x (hN x)
  have hlin := (((innerSL ℝ (E := R2)).hasFDerivAt (x := x - z)).comp x
    ((hasFDerivAt_id x).sub_const z)).const_smul 2
  have hTd := hc.smul hlin
  have hTd' : HasFDerivAt T (G1 (N x) • (2 • (innerSL ℝ (E := R2)).comp (ContinuousLinearMap.id ℝ R2)) +
      (g2 • (2 • innerSL ℝ (x - z))).smulRight (2 • innerSL ℝ (x - z))) x := hTd
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 2) ℝ)]
  simp only [iteratedFDeriv_two_apply]
  rw [show (fun y : R2 => G (‖y - z‖ ^ 2)) = fun y => G (N y) from rfl, hfd.fderiv_eq, hTd'.fderiv]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.coe_coe, EuclideanSpace.basisFun_apply]
  have hNx : N x = (x - z) 0 ^ 2 + (x - z) 1 ^ 2 := by
    simp only [hNdef, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  simp [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right] 
  rw [hd', hNx]
  simp only [PiLp.sub_apply]
  ring


noncomputable def PJ1 : ℝ → ℝ := Pser (Dco cJ)
noncomputable def Qs : ℝ → ℝ := Pser (Sh cS)
noncomputable def Q1 : ℝ → ℝ := Pser (Dco (Sh cS))

lemma Pser_neg (c : ℕ → ℝ) (s : ℝ) : Pser (fun m => -c m) s = -Pser c s := by
  unfold Pser; rw [← tsum_neg]; congr 1; funext m; ring

lemma hasDerivAt_PJ (s : ℝ) : HasDerivAt PJ (PJ1 s) s := hasDerivAt_Pser entire_cJ s
lemma hasDerivAt_PJ1 (s : ℝ) : HasDerivAt PJ1 (Pser (Dco (Dco cJ)) s) s :=
  hasDerivAt_Pser entire_cJ.dco s
lemma hasDerivAt_Qs (s : ℝ) : HasDerivAt Qs (Q1 s) s := hasDerivAt_Pser entire_cS.sh s
lemma hasDerivAt_Q1 (s : ℝ) : HasDerivAt Q1 (Pser (Dco (Dco (Sh cS))) s) s :=
  hasDerivAt_Pser entire_cS.sh.dco s

lemma thetaJ (s : ℝ) : HasDerivAt (fun s => s * PJ1 s) (-PJ s) s := by
  have e : (fun s => s * PJ1 s) = Pser (Sh (Dco cJ)) := funext fun s => mul_Pser entire_cJ.dco s
  rw [e]
  have h := hasDerivAt_Pser entire_cJ.dco.sh s
  have e2 : Pser (Dco (Sh (Dco cJ))) s = -PJ s := by
    rw [show Dco (Sh (Dco cJ)) = fun m => -cJ m from funext coeff_J, Pser_neg]; rfl
  rwa [e2] at h

lemma thetaQ (s : ℝ) : HasDerivAt (fun s => s * Q1 s) (-Qs s - PJ1 s) s := by
  have e : (fun s => s * Q1 s) = Pser (Sh (Dco (Sh cS))) :=
    funext fun s => mul_Pser entire_cS.sh.dco s
  rw [e]
  have h := hasDerivAt_Pser entire_cS.sh.dco.sh s
  have e2 : Pser (Dco (Sh (Dco (Sh cS)))) s = -Qs s - PJ1 s := by
    rw [show Dco (Sh (Dco (Sh cS))) = fun m => -(Sh cS m) - Dco cJ m from funext coeff_S]
    unfold Pser Qs PJ1 Pser
    rw [← tsum_neg, ← (entire_cS.sh.summable s).neg.tsum_sub (entire_cJ.dco.summable s)]
    congr 1; funext m; ring
  rwa [e2] at h

lemma Qs_eq (s : ℝ) : s * PS s = Qs s := mul_Pser entire_cS s

lemma diff_PJ1 : Differentiable ℝ PJ1 := fun s => (hasDerivAt_PJ1 s).differentiableAt
lemma diff_Q1 : Differentiable ℝ Q1 := fun s => (hasDerivAt_Q1 s).differentiableAt

/-- the real radial profiles -/
noncomputable def ell (t : ℝ) : ℝ := -(1 / (4 * Real.pi)) * Real.log t
noncomputable def ell1 (t : ℝ) : ℝ := -(1 / (4 * Real.pi)) * t⁻¹
noncomputable def Jt (A t : ℝ) : ℝ := PJ (A * t)
noncomputable def J1t (A t : ℝ) : ℝ := A * PJ1 (A * t)
noncomputable def Rt (A t : ℝ) : ℝ := Jt A t * ell t + -(1 / (2 * Real.pi)) * Qs (A * t)
noncomputable def R1t (A t : ℝ) : ℝ :=
  J1t A t * ell t + Jt A t * ell1 t + -(1 / (2 * Real.pi)) * (A * Q1 (A * t))

lemma hasDerivAt_ell (t : ℝ) (ht : t ≠ 0) : HasDerivAt ell (ell1 t) t :=
  (Real.hasDerivAt_log ht).const_mul _

lemma hasDerivAt_Jt (A t : ℝ) : HasDerivAt (Jt A) (J1t A t) t := by
  have := (hasDerivAt_PJ (A * t)).comp t ((hasDerivAt_id t).const_mul A)
  exact this.congr_deriv (by simp only [J1t]; ring)

lemma hasDerivAt_Rt (A t : ℝ) (ht : t ≠ 0) : HasDerivAt (Rt A) (R1t A t) t := by
  have hQ := (hasDerivAt_Qs (A * t)).comp t ((hasDerivAt_id t).const_mul A)
  have := ((hasDerivAt_Jt A t).mul (hasDerivAt_ell t ht)).add (hQ.const_mul (-(1 / (2 * Real.pi))))
  exact this.congr_deriv (by simp only [R1t]; ring)

lemma ode_Jt (A t : ℝ) : HasDerivAt (fun t => t * J1t A t) (-A * Jt A t) t := by
  have h := (thetaJ (A * t)).comp t ((hasDerivAt_id t).const_mul A)
  have e : (fun t => t * J1t A t) = (fun s => s * PJ1 s) ∘ fun t => A * id t := by
    funext t; simp [J1t]; ring
  rw [e]; exact h.congr_deriv (by simp only [Jt]; ring)

lemma ode_Rt (A t : ℝ) (ht : 0 < t) : HasDerivAt (fun t => t * R1t A t) (-A * Rt A t) t := by
  set F : ℝ → ℝ := fun t => ((A * t) * PJ1 (A * t)) * ell t + Jt A t * (-(1 / (4 * Real.pi))) +
    -(1 / (2 * Real.pi)) * ((A * t) * Q1 (A * t))
  have hev : F =ᶠ[𝓝 t] fun t => t * R1t A t := by
    filter_upwards [lt_mem_nhds ht] with u hu
    simp only [F, R1t, J1t, ell1]
    field_simp
  have hθJ := (thetaJ (A * t)).comp t ((hasDerivAt_id t).const_mul A)
  have hθQ := (thetaQ (A * t)).comp t ((hasDerivAt_id t).const_mul A)
  have hF : HasDerivAt F ((-PJ (A * t) * (A * 1)) * ell t + ((A * t) * PJ1 (A * t)) * ell1 t +
      J1t A t * (-(1 / (4 * Real.pi))) +
      -(1 / (2 * Real.pi)) * ((-Qs (A * t) - PJ1 (A * t)) * (A * 1))) t := by
    have := ((hθJ.mul (hasDerivAt_ell t ht.ne')).add
      ((hasDerivAt_Jt A t).mul_const (-(1 / (4 * Real.pi))))).add
      (hθQ.const_mul (-(1 / (2 * Real.pi))))
    simp only [Function.comp_def, id] at this
    exact this
  refine (hF.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  simp only [Rt, Jt, J1t, ell, ell1]
  field_simp
  ring

lemma ode_ell (t : ℝ) (ht : 0 < t) : HasDerivAt (fun t => t * ell1 t) 0 t := by
  refine (hasDerivAt_const t (-(1 / (4 * Real.pi)))).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with u hu
  simp only [ell1]; field_simp

lemma contDiff_Qs {n : WithTop ℕ∞} : ContDiff ℝ n Qs := by
  have : Qs = fun s => s * PS s := funext fun s => (Qs_eq s).symm
  rw [this]; exact contDiff_id.mul contDiff_PS


lemma contDiffAt_radial (G : ℝ → ℝ) (z x : R2) (hG : ContDiffAt ℝ 2 G (‖x - z‖ ^ 2)) :
    ContDiffAt ℝ 2 (fun y : R2 => G (‖y - z‖ ^ 2)) x :=
  hG.comp x ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).contDiffAt

lemma lap_ofReal (u : R2 → ℝ) (x : R2) (hu : ContDiffAt ℝ 2 u x) :
    Laplacian.laplacian (fun y => ((u y : ℝ) : ℂ)) x = ((Laplacian.laplacian u x : ℝ) : ℂ) := by
  have := hu.laplacian_CLM_comp_left (l := Complex.ofRealCLM)
  simpa [Function.comp_def] using this

theorem phh (k : ℝ) (hk : 0 ≤ k) (z : R2) :
    IsHelmholtzOn {x | x ≠ z} k (fun x => Phi k x z) := by
  intro x hx
  have hx' : x - z ≠ 0 := sub_ne_zero.mpr hx
  set T := ‖x - z‖ ^ 2 with hT
  have hTpos : 0 < T := by positivity
  have hlogc : ContDiffAt ℝ 2 ell T :=
    contDiffAt_const.mul (Real.contDiffAt_log.mpr hTpos.ne')
  have hell_ev : ∀ᶠ t in 𝓝 T, HasDerivAt ell (ell1 t) t := by
    filter_upwards [lt_mem_nhds hTpos] with t ht
    exact hasDerivAt_ell t ht.ne'
  have hell1d : DifferentiableAt ℝ ell1 T :=
    (differentiableAt_const _).mul (differentiableAt_inv hTpos.ne')
  rcases hk.lt_or_eq with hk | hk
  · -- `k > 0`
    set A : ℝ := k ^ 2 / 4
    set β : ℂ := Complex.I / 4 -
      (((Real.log (k / 2) + Real.eulerMascheroniConstant) / (2 * Real.pi) : ℝ) : ℂ)
    have hloc : (fun y => Phi k y z) =ᶠ[𝓝 x]
        fun y => ((Rt A (‖y - z‖ ^ 2) : ℝ) : ℂ) + β * ((Jt A (‖y - z‖ ^ 2) : ℝ) : ℂ) := by
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy
      rw [phi_decomp k hk y z hy, aF_eq, phi0_eq]
      simp only [bF, Rt, Jt, ell, β, A]
      have htq : tq k (y - z) = k ^ 2 / 4 * ‖y - z‖ ^ 2 := by unfold tq; ring
      rw [htq, ← Qs_eq]
      push_cast
      ring
    rw [(laplacian_congr_nhds hloc).eq_of_nhds, show (fun x => Phi k x z) x = _ from hloc.eq_of_nhds]
    have hJc : ContDiffAt ℝ 2 (Jt A) T :=
      (contDiff_PJ.comp (contDiff_const.mul contDiff_id)).contDiffAt
    have hRc : ContDiffAt ℝ 2 (Rt A) T :=
      (hJc.mul hlogc).add (contDiffAt_const.mul
        (contDiff_Qs.comp (contDiff_const.mul contDiff_id)).contDiffAt)
    have h1 := contDiffAt_radial (Rt A) z x hRc
    have h2 := contDiffAt_radial (Jt A) z x hJc
    have hc1 : ContDiffAt ℝ 2 (fun y => ((Rt A (‖y - z‖ ^ 2) : ℝ) : ℂ)) x :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp x h1
    have hc2 : ContDiffAt ℝ 2 (fun y => ((Jt A (‖y - z‖ ^ 2) : ℝ) : ℂ)) x :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp x h2
    have hadd := hc1.laplacian_add (hc2.const_smul β)
    simp only [Pi.add_def, smul_eq_mul] at hadd
    rw [hadd]
    have hsm := laplacian_smul (f := fun y => ((Jt A (‖y - z‖ ^ 2) : ℝ) : ℂ)) β hc2
    simp only [Pi.smul_def, smul_eq_mul] at hsm
    rw [hsm, lap_ofReal _ x h1, lap_ofReal _ x h2]
    have hR := lap_radial (Rt A) (R1t A) z x (-A * Rt A T)
      (by filter_upwards [lt_mem_nhds hTpos] with t ht; exact hasDerivAt_Rt A t ht.ne')
      (by
        have hlin : DifferentiableAt ℝ (fun t : ℝ => A * t) T :=
          (differentiableAt_const A).mul differentiableAt_id
        have hP := (diff_PJ1 (A * T)).comp T hlin
        have hQ := (diff_Q1 (A * T)).comp T hlin
        have hl := (hasDerivAt_ell T hTpos.ne').differentiableAt
        have hJd := (hasDerivAt_Jt A T).differentiableAt
        exact ((((differentiableAt_const A).mul hP).mul hl).add (hJd.mul hell1d)).add
          ((differentiableAt_const _).mul ((differentiableAt_const A).mul hQ)))
      (ode_Rt A T hTpos)
    have hJ := lap_radial (Jt A) (J1t A) z x (-A * Jt A T)
      (Eventually.of_forall fun t => hasDerivAt_Jt A t)
      ((differentiableAt_const A).mul ((diff_PJ1 (A * T)).comp T
        ((differentiableAt_const A).mul differentiableAt_id)))
      (ode_Jt A T)
    rw [hR, hJ]
    simp only [A]
    push_cast
    ring
  · -- `k = 0`
    subst hk
    have hloc : (fun y => Phi 0 y z) = fun y => ((ell (‖y - z‖ ^ 2) : ℝ) : ℂ) := by
      funext y; rw [phi0_eq]; rfl
    rw [hloc, lap_ofReal _ x (contDiffAt_radial ell z x hlogc),
      lap_radial ell ell1 z x 0 hell_ev hell1d (ode_ell T hTpos)]
    simp


lemma energy_bound (G G1 : ℝ → ℝ) (A : ℝ) (hA : 0 < A) (t0 : ℝ) (ht0 : 0 < t0)
    (hG : ∀ t, 0 < t → HasDerivAt G (G1 t) t) (hG1 : ∀ t, 0 < t → DifferentiableAt ℝ G1 t)
    (hode : ∀ t, 0 < t → HasDerivAt (fun t => t * G1 t) (-A * G t) t) :
    ∃ M, ∀ t, t0 ≤ t → |G t| ≤ M ∧ |G1 t| * Real.sqrt t ≤ M := by
  set E : ℝ → ℝ := fun t => A * G t ^ 2 + t * G1 t ^ 2 with hE
  have hEd : ∀ t, 0 < t → HasDerivAt E (-(G1 t) ^ 2) t := by
    intro t ht
    have hg2 := (hG1 t ht).hasDerivAt
    have hrel : -A * G t = G1 t + t * deriv G1 t := by
      have := (hasDerivAt_id t).mul hg2
      simp only [id, one_mul] at this
      exact (hode t ht).unique this
    have h := (((hG t ht).pow 2).const_mul A).add ((hasDerivAt_id t).mul (hg2.pow 2))
    refine h.congr_deriv ?_
    simp only [id, Nat.cast_ofNat, Pi.pow_apply]
    linear_combination (-2 * G1 t) * hrel
  have hanti : AntitoneOn E (Set.Ici t0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici t0) ?_ ?_ ?_
    · exact fun t ht => (hEd t (lt_of_lt_of_le ht0 ht)).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact (hEd t (lt_trans ht0 ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hEd t (lt_trans ht0 ht)).deriv]
      nlinarith [sq_nonneg (G1 t)]
  refine ⟨Real.sqrt (E t0 / A) + Real.sqrt (E t0), fun t ht => ?_⟩
  have htpos : 0 < t := lt_of_lt_of_le ht0 ht
  have hEt : E t ≤ E t0 := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  have h1 : A * G t ^ 2 ≤ E t0 := by
    have : 0 ≤ t * G1 t ^ 2 := by positivity
    simp only [hE] at hEt ⊢; linarith
  have h2 : t * G1 t ^ 2 ≤ E t0 := by
    have : 0 ≤ A * G t ^ 2 := by positivity
    simp only [hE] at hEt ⊢; linarith
  constructor
  · have : |G t| ≤ Real.sqrt (E t0 / A) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by rw [le_div_iff₀ hA]; linarith)
    linarith [Real.sqrt_nonneg (E t0)]
  · have : |G1 t| * Real.sqrt t ≤ Real.sqrt (E t0) := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg _)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    linarith [Real.sqrt_nonneg (E t0 / A)]

lemma R1t_diff (A t : ℝ) (ht : 0 < t) : DifferentiableAt ℝ (R1t A) t := by
  have hlin : DifferentiableAt ℝ (fun t : ℝ => A * t) t :=
    (differentiableAt_const A).mul differentiableAt_id
  have hP := (diff_PJ1 (A * t)).comp t hlin
  have hQ := (diff_Q1 (A * t)).comp t hlin
  have hl := (hasDerivAt_ell t ht.ne').differentiableAt
  have hJd := (hasDerivAt_Jt A t).differentiableAt
  have hl1 : DifferentiableAt ℝ ell1 t := (differentiableAt_const _).mul (differentiableAt_inv ht.ne')
  exact ((((differentiableAt_const A).mul hP).mul hl).add (hJd.mul hl1)).add
    ((differentiableAt_const _).mul ((differentiableAt_const A).mul hQ))

lemma J1t_diff (A t : ℝ) : DifferentiableAt ℝ (J1t A) t :=
  (differentiableAt_const A).mul ((diff_PJ1 (A * t)).comp t
    ((differentiableAt_const A).mul differentiableAt_id))

theorem pba (k : ℝ) (hk : 0 < k) (z : R2) (d : ℝ) (hd : 0 < d) :
    ∃ C : ℝ, ∀ x : R2, d ≤ ‖x - z‖ →
      ‖Phi k x z‖ ≤ C ∧ ‖fderiv ℝ (fun x' => Phi k x' z) x‖ ≤ C := by
  set A : ℝ := k ^ 2 / 4
  have hA : 0 < A := by positivity
  set β : ℂ := Complex.I / 4 -
    (((Real.log (k / 2) + Real.eulerMascheroniConstant) / (2 * Real.pi) : ℝ) : ℂ)
  obtain ⟨MR, hMR⟩ := energy_bound (Rt A) (R1t A) A hA (d ^ 2) (by positivity)
    (fun t ht => hasDerivAt_Rt A t ht.ne') (fun t ht => R1t_diff A t ht) (fun t ht => ode_Rt A t ht)
  obtain ⟨MJ, hMJ⟩ := energy_bound (Jt A) (J1t A) A hA (d ^ 2) (by positivity)
    (fun t _ => hasDerivAt_Jt A t) (fun t _ => J1t_diff A t) (fun t _ => ode_Jt A t)
  have hMR0 : 0 ≤ MR := (abs_nonneg _).trans (hMR (d ^ 2) le_rfl).1
  have hMJ0 : 0 ≤ MJ := (abs_nonneg _).trans (hMJ (d ^ 2) le_rfl).1
  refine ⟨3 * (MR + ‖β‖ * MJ), fun x hx => ?_⟩
  have hxz : x ≠ z := by
    intro h; rw [h, sub_self, norm_zero] at hx; linarith
  set t := ‖x - z‖ ^ 2 with htdef
  have htpos : 0 < t := by have : 0 < ‖x - z‖ := by linarith
                           positivity
  have ht0 : d ^ 2 ≤ t := by rw [htdef]; gcongr
  have hsq : Real.sqrt t = ‖x - z‖ := by rw [htdef, Real.sqrt_sq (norm_nonneg _)]
  have hloc : (fun y => Phi k y z) =ᶠ[𝓝 x]
      fun y => ((Rt A (‖y - z‖ ^ 2) : ℝ) : ℂ) + β * ((Jt A (‖y - z‖ ^ 2) : ℝ) : ℂ) := by
    filter_upwards [isOpen_ne.mem_nhds hxz] with y hy
    rw [phi_decomp k hk y z hy, aF_eq, phi0_eq]
    simp only [bF, Rt, Jt, ell, β, A]
    have htq : tq k (y - z) = k ^ 2 / 4 * ‖y - z‖ ^ 2 := by unfold tq; ring
    rw [htq, ← Qs_eq]
    push_cast
    ring
  obtain ⟨hR1, hR2⟩ := hMR t ht0
  obtain ⟨hJ1, hJ2⟩ := hMJ t ht0
  have hβ := norm_nonneg β
  constructor
  · rw [hloc.eq_of_nhds]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have := mul_le_mul_of_nonneg_left hJ1 hβ
    nlinarith
  · have hN : ∀ y, HasFDerivAt (fun y : R2 => ‖y - z‖ ^ 2) (2 • innerSL ℝ (y - z)) y := fun y =>
      (((hasFDerivAt_id y).sub_const z).norm_sq).congr_fderiv (by ext v; simp)
    have hRx := (hasDerivAt_Rt A t htpos.ne').comp_hasFDerivAt x (hN x)
    have hJx := (hasDerivAt_Jt A t).comp_hasFDerivAt x (hN x)
    have hsum := (Complex.ofRealCLM.hasFDerivAt.comp x hRx).add
      ((Complex.ofRealCLM.hasFDerivAt.comp x hJx).const_mul β)
    rw [hloc.fderiv_eq]
    have hsum' : HasFDerivAt (fun y => ((Rt A (‖y - z‖ ^ 2) : ℝ) : ℂ) + β * ((Jt A (‖y - z‖ ^ 2) : ℝ) : ℂ))
        (Complex.ofRealCLM.comp (R1t A t • (2 • innerSL ℝ (x - z))) +
          β • Complex.ofRealCLM.comp (J1t A t • (2 • innerSL ℝ (x - z)))) x := hsum
    rw [hsum'.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smul_apply, Complex.ofRealCLM_apply, smul_eq_mul, nsmul_eq_mul,
      innerSL_apply_apply, Nat.cast_ofNat]
    have hin := abs_real_inner_le_norm (x - z) v
    have hv := norm_nonneg v
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_mul, abs_mul, abs_mul, abs_two]
    rw [hsq] at hR2 hJ2
    have e1 : |R1t A t| * (2 * |@inner ℝ R2 _ (x - z) v|) ≤ 2 * MR * ‖v‖ := by
      have := mul_le_mul_of_nonneg_left hin (abs_nonneg (R1t A t))
      nlinarith
    have e2 : |J1t A t| * (2 * |@inner ℝ R2 _ (x - z) v|) ≤ 2 * MJ * ‖v‖ := by
      have := mul_le_mul_of_nonneg_left hin (abs_nonneg (J1t A t))
      nlinarith
    have := mul_le_mul_of_nonneg_left e2 hβ
    rw [show |2 * @inner ℝ R2 _ (x - z) v| = 2 * |@inner ℝ R2 _ (x - z) v| by
      rw [abs_mul, abs_two]]
    nlinarith [mul_nonneg hMR0 hv, mul_nonneg (mul_nonneg hβ hMJ0) hv]


lemma decay_profile (G G1 : ℝ → ℝ) (A : ℝ) (hA : 0 < A)
    (hG : ∀ t, 0 < t → HasDerivAt G (G1 t) t)
    (hG1 : ∀ t, 0 < t → HasDerivAt G1 ((-A * G t - G1 t) / t) t) :
    ∃ M, ∀ t, 1 ≤ t → |G t| ≤ M * t ^ (-(1 / 4 : ℝ)) ∧
      |G1 t| * Real.sqrt t ≤ M * t ^ (-(1 / 4 : ℝ)) := by
  set g : ℝ → ℝ := fun r => G (r ^ 2)
  set g1 : ℝ → ℝ := fun r => 2 * r * G1 (r ^ 2)
  have hg : ∀ r, 0 < r → HasDerivAt g (g1 r) r := by
    intro r hr
    have := (hG (r ^ 2) (by positivity)).comp r (hasDerivAt_pow 2 r)
    refine this.congr_deriv ?_
    simp only [g1, Nat.cast_ofNat, pow_one]; ring
  have hg1 : ∀ r, 0 < r → HasDerivAt g1 (-(g1 r) / r - 4 * A * g r) r := by
    intro r hr
    have h1 := (hG1 (r ^ 2) (by positivity)).comp r (hasDerivAt_pow 2 r)
    have h2 := ((hasDerivAt_id r).const_mul 2).mul h1
    refine h2.congr_deriv ?_
    simp only [g1, g, id, Nat.cast_ofNat, pow_one, Function.comp_def]
    field_simp
    ring
  set u : ℝ → ℝ := fun r => Real.sqrt r * g r
  set u1 : ℝ → ℝ := fun r => g r / (2 * Real.sqrt r) + Real.sqrt r * g1 r
  have hsq : ∀ r, 0 < r → HasDerivAt Real.sqrt (1 / (2 * Real.sqrt r)) r := fun r hr => by
    simpa using Real.hasDerivAt_sqrt hr.ne'
  have hu : ∀ r, 0 < r → HasDerivAt u (u1 r) r := by
    intro r hr
    have := (hsq r hr).mul (hg r hr)
    refine this.congr_deriv ?_
    simp only [u1]; ring
  have hu1 : ∀ r, 0 < r → HasDerivAt u1 (-(4 * A + 1 / (4 * r ^ 2)) * u r) r := by
    intro r hr
    have hs := Real.sqrt_pos.mpr hr
    have hss : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr.le
    have h1 := (hg r hr).div ((hsq r hr).const_mul 2) (by positivity)
    have h2 := (hsq r hr).mul (hg1 r hr)
    refine (h1.add h2).congr_deriv ?_
    simp only [u, u1]
    field_simp
    have h2 : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr.le
    have h4 : Real.sqrt r ^ 4 = r ^ 2 := by
      rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, h2]
    rw [h4, h2]
    ring
  set E : ℝ → ℝ := fun r => u1 r ^ 2 + (4 * A + 1 / (4 * r ^ 2)) * u r ^ 2
  have hE : ∀ r, 0 < r → HasDerivAt E (-(u r ^ 2) / (2 * r ^ 3)) r := by
    intro r hr
    have hc : HasDerivAt (fun r : ℝ => 4 * A + 1 / (4 * r ^ 2)) (-(1 / (2 * r ^ 3))) r := by
      have := ((hasDerivAt_pow 2 r).const_mul 4).inv (by positivity)
      have h := this.const_add (4 * A)
      refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
      · field_simp; ring
      · filter_upwards with s; simp [one_div]
    have := ((hu1 r hr).pow 2).add (hc.mul ((hu r hr).pow 2))
    refine this.congr_deriv ?_
    simp only [Nat.cast_ofNat, Pi.pow_apply]
    field_simp
    ring
  have hanti : AntitoneOn E (Set.Ici 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 1) ?_ ?_ ?_
    · exact fun r hr => (hE r (lt_of_lt_of_le one_pos hr)).continuousAt.continuousWithinAt
    · intro r hr; rw [interior_Ici] at hr
      exact (hE r (lt_trans one_pos hr)).differentiableAt.differentiableWithinAt
    · intro r hr; rw [interior_Ici] at hr
      have hr0 : 0 < r := lt_trans one_pos hr
      rw [(hE r hr0).deriv]
      have : 0 ≤ u r ^ 2 / (2 * r ^ 3) := by positivity
      rw [neg_div]; linarith
  set E1 := E 1
  have hE1 : 0 ≤ E1 := by simp only [E1, E]; positivity
  set Mu := Real.sqrt (E1 / (4 * A))
  refine ⟨Mu + (Real.sqrt E1 + Mu / 2) / 2, fun t ht => ?_⟩
  set r := Real.sqrt t with hrdef
  have hr1 : 1 ≤ r := by rw [hrdef, Real.one_le_sqrt]; exact ht
  have hr0 : 0 < r := by linarith
  have hrr : r * r = t := Real.mul_self_sqrt (by linarith)
  have hEr : E r ≤ E1 := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hr1) hr1
  have hb1 : 4 * A * u r ^ 2 ≤ E1 := by
    have : 0 ≤ u1 r ^ 2 + 1 / (4 * r ^ 2) * u r ^ 2 := by positivity
    simp only [E] at hEr; nlinarith
  have hb2 : u1 r ^ 2 ≤ E1 := by
    have : 0 ≤ (4 * A + 1 / (4 * r ^ 2)) * u r ^ 2 := by positivity
    simp only [E] at hEr; linarith
  have hu_b : |u r| ≤ Mu := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by rw [le_div_iff₀ (by positivity)]; linarith)
  have hu1_b : |u1 r| ≤ Real.sqrt E1 := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hb2
  have hsr : Real.sqrt r = t ^ (1 / 4 : ℝ) := by
    rw [hrdef, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]; norm_num
  have hsrp : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr0
  have htm : t ^ (-(1 / 4 : ℝ)) = 1 / Real.sqrt r := by
    rw [Real.rpow_neg (by linarith), hsr]; exact (one_div _).symm
  have hgt : G t = g r := by simp only [g]; rw [hrdef, Real.sq_sqrt (by linarith)]
  have hg1t : G1 t * Real.sqrt t = g1 r / 2 := by
    simp only [g1]; rw [hrdef, Real.sq_sqrt (by linarith)]; ring
  have hgr : |g r| ≤ Mu / Real.sqrt r := by
    rw [le_div_iff₀ hsrp]
    have : |u r| = Real.sqrt r * |g r| := by
      simp only [u]; rw [abs_mul, abs_of_pos hsrp]
    linarith
  have hMu : 0 ≤ Mu := Real.sqrt_nonneg _
  have hs1 : 1 ≤ Real.sqrt r := by rw [Real.one_le_sqrt]; exact hr1
  rw [htm, hgt]
  constructor
  · calc |g r| ≤ Mu / Real.sqrt r := hgr
      _ ≤ (Mu + (Real.sqrt E1 + Mu / 2) / 2) * (1 / Real.sqrt r) := by
          rw [div_eq_mul_one_div]
          gcongr
          have : 0 ≤ (Real.sqrt E1 + Mu / 2) / 2 := by positivity
          linarith
  · rw [show |G1 t| * Real.sqrt t = |G1 t * Real.sqrt t| by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg t)], hg1t]
    have hu1e : g1 r = (u1 r - g r / (2 * Real.sqrt r)) / Real.sqrt r := by
      simp only [u1]; field_simp; ring
    have h2 : |g r / (2 * Real.sqrt r)| ≤ Mu / 2 := by
      rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.sqrt r), div_le_div_iff₀
        (by positivity) (by norm_num)]
      have := hgr; rw [le_div_iff₀ hsrp] at this
      nlinarith [mul_le_mul_of_nonneg_left hs1 (abs_nonneg (g r)), mul_le_mul_of_nonneg_left hs1 hMu]
    rw [hu1e, abs_div, abs_div, abs_of_pos hsrp, abs_two]
    have h3 : |u1 r - g r / (2 * Real.sqrt r)| ≤ Real.sqrt E1 + Mu / 2 :=
      (abs_sub _ _).trans (add_le_add hu1_b h2)
    calc |u1 r - g r / (2 * Real.sqrt r)| / Real.sqrt r / 2 ≤
        (Real.sqrt E1 + Mu / 2) / Real.sqrt r / 2 := by gcongr
      _ ≤ (Mu + (Real.sqrt E1 + Mu / 2) / 2) * (1 / Real.sqrt r) := by
          rw [div_div, mul_one_div, div_le_div_iff₀ (by positivity) hsrp]
          nlinarith [Real.sqrt_nonneg E1]


noncomputable def Qp (k : ℝ) (t : ℝ) : ℂ :=
  (Rt (k ^ 2 / 4) t : ℂ) + (Complex.I / 4 -
    (((Real.log (k / 2) + Real.eulerMascheroniConstant) / (2 * Real.pi) : ℝ) : ℂ)) *
    (Jt (k ^ 2 / 4) t : ℂ)

noncomputable def Qp1 (k : ℝ) (t : ℝ) : ℂ :=
  (R1t (k ^ 2 / 4) t : ℂ) + (Complex.I / 4 -
    (((Real.log (k / 2) + Real.eulerMascheroniConstant) / (2 * Real.pi) : ℝ) : ℂ)) *
    (J1t (k ^ 2 / 4) t : ℂ)

lemma phi_eq_Qp (k : ℝ) (hk : 0 < k) (y z : R2) (hy : y ≠ z) :
    Phi k y z = Qp k (‖y - z‖ ^ 2) := by
  rw [phi_decomp k hk y z hy, aF_eq, phi0_eq]
  simp only [Qp, bF, Rt, Jt, ell]
  have htq : tq k (y - z) = k ^ 2 / 4 * ‖y - z‖ ^ 2 := by unfold tq; ring
  rw [htq, ← Qs_eq]
  push_cast
  ring

lemma hasDerivAt_Qp (k t : ℝ) (ht : t ≠ 0) : HasDerivAt (Qp k) (Qp1 k t) t := by
  have h := ((hasDerivAt_Rt (k ^ 2 / 4) t ht).ofReal_comp).add
    (((hasDerivAt_Jt (k ^ 2 / 4) t).ofReal_comp).const_mul (Complex.I / 4 -
    (((Real.log (k / 2) + Real.eulerMascheroniConstant) / (2 * Real.pi) : ℝ) : ℂ)))
  exact h


/-- the kernel of the radiation condition, explicitly -/
lemma dPhi_dy2_eq (k : ℝ) (hk : 0 < k) (x : R2) (h t : ℝ) (hx : x 1 < h) :
    dPhi_dy2 k x (pt t h) = 2 * ((h - x 1 : ℝ) : ℂ) * Qp1 k ((x 0 - t) ^ 2 + (x 1 - h) ^ 2) := by
  unfold dPhi_dy2
  have hpt0 : (pt t h) 0 = t := by simp [pt]
  have hpt1 : (pt t h) 1 = h := by simp [pt]
  rw [hpt0, hpt1]
  set ρ : ℝ → ℝ := fun s => (x 0 - t) ^ 2 + (x 1 - s) ^ 2
  have hρ : ∀ s, ‖x - pt t s‖ ^ 2 = ρ s := fun s => by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
    simp [pt, ρ, sq_abs]
  have hρpos : 0 < ρ h := by simp only [ρ]; nlinarith [sq_nonneg (x 0 - t), sq_pos_of_pos (sub_pos.mpr hx)]
  have hne : ∀ s, x 1 < s → x ≠ pt t s := fun s hs heq => by
    have := congrArg (fun y : R2 => y 1) heq
    simp [pt] at this; linarith
  have hev : (fun s => Phi k x (pt t s)) =ᶠ[𝓝 h] fun s => Qp k (ρ s) := by
    filter_upwards [lt_mem_nhds hx] with s hs
    rw [phi_eq_Qp k hk x (pt t s) (hne s hs), hρ]
  rw [hev.deriv_eq]
  have hρd : HasDerivAt ρ (2 * (h - x 1)) h := by
    have := ((hasDerivAt_const h (x 1)).sub (hasDerivAt_id h)).pow 2 |>.const_add ((x 0 - t) ^ 2)
    refine this.congr_deriv ?_
    simp; ring
  have hc := (hasDerivAt_Qp k (ρ h) hρpos.ne').scomp h hρd
  have e : (fun s => Qp k (ρ s)) = Qp k ∘ ρ := rfl
  rw [e, hc.deriv, Complex.real_smul]
  push_cast
  ring

lemma Qp1_bound (k : ℝ) (hk : 0 < k) :
    ∃ C : ℝ, ∀ ρ : ℝ, 1 ≤ ρ → ‖Qp1 k ρ‖ ≤ C * ρ ^ (-(3 / 4 : ℝ)) := by
  obtain ⟨C0, hC0⟩ := phi_decay k hk
  refine ⟨C0 / 2, fun ρ hρ => ?_⟩
  set r := Real.sqrt ρ with hrdef
  have hr1 : 1 ≤ r := Real.one_le_sqrt.mpr hρ
  have hr0 : 0 < r := by linarith
  have hrr : r ^ 2 = ρ := Real.sq_sqrt (by linarith)
  set y : R2 := EuclideanSpace.single 0 r
  have hy : ‖y - 0‖ = r := by
    rw [sub_zero, EuclideanSpace.norm_single, Real.norm_eq_abs, abs_of_pos hr0]
  have hy0 : y ≠ 0 := fun h => by rw [h, sub_zero, norm_zero] at hy; linarith
  obtain ⟨-, hgrad⟩ := hC0 0 y (by rw [hy]; exact hr1)
  rw [hy] at hgrad
  -- the derivative in the radial direction
  have hloc : (fun y' => Phi k y' 0) =ᶠ[𝓝 y] fun y' => Qp k (‖y' - 0‖ ^ 2) := by
    filter_upwards [isOpen_ne.mem_nhds hy0] with w hw
    exact phi_eq_Qp k hk w 0 hw
  have hN : HasFDerivAt (fun y' : R2 => ‖y' - 0‖ ^ 2) (2 • innerSL ℝ (y - 0)) y :=
    (((hasFDerivAt_id y).sub_const 0).norm_sq).congr_fderiv (by ext v; simp)
  have hPx : HasDerivAt (Qp k) (Qp1 k (‖y - 0‖ ^ 2)) ((fun y' : R2 => ‖y' - 0‖ ^ 2) y) :=
    hasDerivAt_Qp k _ (by rw [hy]; positivity)
  have hF := hPx.hasFDerivAt.comp y hN
  have hF' : HasFDerivAt (fun y' => Qp k (‖y' - 0‖ ^ 2))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Qp1 k (‖y - 0‖ ^ 2))).comp
        (2 • innerSL ℝ (y - 0))) y := hF
  set u : R2 := r⁻¹ • (y - 0)
  have hu : ‖u‖ = 1 := by
    simp only [u, norm_smul, hy, Real.norm_eq_abs, abs_inv, abs_of_pos hr0]; field_simp
  have hval : fderiv ℝ (fun y' => Phi k y' 0) y u = ((2 * r : ℝ) : ℂ) * Qp1 k ρ := by
    rw [hloc.fderiv_eq, hF'.fderiv]
    simp only [ContinuousLinearMap.coe_comp', Function.comp_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply, u]
    rw [hy, hrr]
    simp only [ContinuousLinearMap.smul_apply, innerSL_apply_apply, inner_smul_right,
      real_inner_self_eq_norm_sq, hy, nsmul_eq_mul]
    rw [Complex.real_smul]
    congr 1
    push_cast
    field_simp
  have hle : ‖fderiv ℝ (fun y' => Phi k y' 0) y u‖ ≤ C0 * r ^ (-(1 / 2 : ℝ)) := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [hu, mul_one]; exact hgrad
  rw [hval, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at hle
  have hr32 : r ^ (-(1 / 2 : ℝ)) / (2 * r) = ρ ^ (-(3 / 4 : ℝ)) / 2 := by
    rw [hrdef, Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]
    have hρ0 : 0 < ρ := by linarith
    rw [show (1 / 2 : ℝ) * -(1 / 2) = -(3 / 4) + 1 / 2 by norm_num, Real.rpow_add hρ0]
    have : 0 < ρ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hρ0 _
    field_simp
  have : ‖Qp1 k ρ‖ ≤ C0 * r ^ (-(1 / 2 : ℝ)) / (2 * r) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  calc ‖Qp1 k ρ‖ ≤ C0 * r ^ (-(1 / 2 : ℝ)) / (2 * r) := this
    _ = C0 * (r ^ (-(1 / 2 : ℝ)) / (2 * r)) := by ring
    _ = C0 / 2 * ρ ^ (-(3 / 4 : ℝ)) := by rw [hr32]; ring

theorem hki (k : ℝ) (hk : 0 < k) (h : ℝ) (z : R2) (hz : h < z 1)
    (v : R2 → ℂ) (hv : ContDiffOn ℝ 2 v {x | x 1 < z 1})
    (hH : IsHelmholtzOn {x | x 1 < z 1} k v)
    (hdec : ∃ C : ℝ, ∀ x : R2, x 1 ≤ h → 1 ≤ ‖x - z‖ →
      ‖v x‖ ≤ C * ‖x - z‖ ^ (-(1 / 2 : ℝ)) ∧
      ‖fderiv ℝ v x‖ ≤ C * ‖x - z‖ ^ (-(1 / 2 : ℝ)) ∧
      ‖fderiv ℝ v x (‖x - z‖⁻¹ • (x - z)) - Complex.I * k * v x‖ ≤ C * ‖x - z‖ ^ (-(3 / 2 : ℝ))) :
    ∀ x ∈ Uminus h, MeasureTheory.Integrable (fun t : ℝ => dPhi_dy2 k x (pt t h) * v (pt t h)) := by
  intro x hx
  have hx1 : x 1 < h := hx
  obtain ⟨Cv, hCv⟩ := hdec
  obtain ⟨CQ, hCQ⟩ := Qp1_bound k hk
  set ρ : ℝ → ℝ := fun t => (x 0 - t) ^ 2 + (x 1 - h) ^ 2 with hρdef
  have hρpos : ∀ t, 0 < ρ t := fun t => by
    simp only [ρ]; nlinarith [sq_nonneg (x 0 - t), sq_pos_of_pos (sub_pos.mpr hx1)]
  set F : ℝ → ℂ := fun t => dPhi_dy2 k x (pt t h) * v (pt t h)
  have hFe : ∀ t, F t = 2 * ((h - x 1 : ℝ) : ℂ) * Qp1 k (ρ t) * v (pt t h) := fun t => by
    simp only [F]; rw [dPhi_dy2_eq k hk x h t hx1]
  -- continuity
  have hQc : ContinuousOn (Qp1 k) (Set.Ioi 0) := by
    intro t ht
    have ht0 : 0 < t := ht
    refine ContinuousAt.continuousWithinAt ?_
    have h1 := (R1t_diff (k ^ 2 / 4) t ht0).continuousAt
    have h2 := (J1t_diff (k ^ 2 / 4) t).continuousAt
    exact (Complex.continuous_ofReal.continuousAt.comp h1).add
      (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp h2))
  have hptc : Continuous fun t : ℝ => pt t h := by
    unfold pt; fun_prop
  have hvc : Continuous fun t : ℝ => v (pt t h) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hmem : pt t h ∈ {y : R2 | y 1 < z 1} := by simp [pt]; exact hz
    have hca : ContinuousAt v (pt t h) := hv.continuousOn.continuousAt
      ((isOpen_lt (by fun_prop) continuous_const).mem_nhds hmem)
    exact hca.comp (f := fun t : ℝ => pt t h) hptc.continuousAt
  have hρc : Continuous ρ := by simp only [ρ]; fun_prop
  have hFc : Continuous F := by
    have : Continuous fun t => 2 * ((h - x 1 : ℝ) : ℂ) * Qp1 k (ρ t) * v (pt t h) :=
      ((continuous_const.mul (hQc.comp_continuous hρc hρpos)).mul hvc)
    exact this.congr fun t => (hFe t).symm
  set T : ℝ := 2 * (|x 0| + |z 0| + 1) with hTdef
  have hT2 : 2 ≤ T := by have := abs_nonneg (x 0); have := abs_nonneg (z 0); linarith
  set CQ' := max CQ 0
  set Cv' := max Cv 0
  set K : ℝ := 2 * |h - x 1| * CQ' * Cv'
  have hfar : ∀ t : ℝ, T ≤ |t| → ‖F t‖ ≤ K * 4 / t ^ 2 := by
    intro t ht
    set s := |t| / 2 with hsdef
    have hs1 : 1 ≤ s := by rw [hsdef]; linarith
    have hs0 : 0 < s := by linarith
    have ha0 : |x 0| ≤ s := by rw [hsdef]; linarith [abs_nonneg (z 0)]
    have hb0 : |z 0| ≤ s := by rw [hsdef]; linarith [abs_nonneg (x 0)]
    have hts : |t| = 2 * s := by rw [hsdef]; ring
    -- `ρ t ≥ s²`
    have hρs : s ^ 2 ≤ ρ t := by
      have h1 : s ≤ |x 0 - t| := by
        have := abs_sub_abs_le_abs_sub t (x 0)
        rw [abs_sub_comm] at this; linarith
      simp only [ρ]
      nlinarith [sq_abs (x 0 - t), sq_nonneg (x 1 - h), mul_self_le_mul_self hs0.le h1]
    have hρ1 : 1 ≤ ρ t := le_trans (by nlinarith) hρs
    -- `‖pt t h - z‖ ≥ s`
    have hds : s ≤ ‖pt t h - z‖ := by
      have h1 : |(pt t h - z) 0| ≤ ‖pt t h - z‖ := by
        have := EuclideanSpace.norm_eq (pt t h - z)
        rw [this, Fin.sum_univ_two]
        refine Real.abs_le_sqrt ?_
        rw [Real.norm_eq_abs, sq_abs]
        nlinarith [sq_nonneg ‖(pt t h - z) 1‖]
      have h2 : (pt t h - z) 0 = t - z 0 := by simp [pt]
      rw [h2] at h1
      have := abs_sub_abs_le_abs_sub t (z 0)
      linarith
    have hd1 : 1 ≤ ‖pt t h - z‖ := hs1.trans hds
    obtain ⟨hv1, -, -⟩ := hCv (pt t h) (by simp [pt]) hd1
    have hQ := hCQ (ρ t) hρ1
    -- powers
    have p1 : ρ t ^ (-(3 / 4 : ℝ)) ≤ s ^ (-(3 / 2 : ℝ)) := by
      have := Real.rpow_le_rpow_of_nonpos (by positivity) hρs (show -(3 / 4 : ℝ) ≤ 0 by norm_num)
      refine this.trans (le_of_eq ?_)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]; norm_num
    have p2 : ‖pt t h - z‖ ^ (-(1 / 2 : ℝ)) ≤ s ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hs0 hds (by norm_num)
    have p3 : s ^ (-(3 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)) = 4 / t ^ 2 := by
      rw [← Real.rpow_add hs0, show -(3 / 2 : ℝ) + -(1 / 2) = -2 by norm_num, Real.rpow_neg hs0.le,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← sq_abs t, hts]
      field_simp; ring
    have hQ' : ‖Qp1 k (ρ t)‖ ≤ CQ' * s ^ (-(3 / 2 : ℝ)) :=
      hQ.trans (mul_le_mul (le_max_left _ _) p1 (by positivity) (le_max_right _ _))
    have hv' : ‖v (pt t h)‖ ≤ Cv' * s ^ (-(1 / 2 : ℝ)) :=
      hv1.trans (mul_le_mul (le_max_left _ _) p2 (by positivity) (le_max_right _ _))
    rw [hFe t, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
    calc 2 * |h - x 1| * ‖Qp1 k (ρ t)‖ * ‖v (pt t h)‖
        ≤ 2 * |h - x 1| * (CQ' * s ^ (-(3 / 2 : ℝ))) * (Cv' * s ^ (-(1 / 2 : ℝ))) := by gcongr
      _ = K * (s ^ (-(3 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ))) := by simp only [K]; ring
      _ = K * 4 / t ^ 2 := by rw [p3]; ring
  -- near bound
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn
    hFc.continuousOn
  set M : ℝ := max (max B 0 * (1 + T ^ 2)) (K * 8)
  have hK0 : 0 ≤ K := by positivity
  have hglob : ∀ t : ℝ, ‖F t‖ ≤ M * (1 + t ^ 2)⁻¹ := by
    intro t
    have hpos : 0 < 1 + t ^ 2 := by positivity
    rcases le_or_gt |t| T with h1 | h1
    · have hmem : t ∈ Set.Icc (-T) T := ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
      have := (hB t hmem).trans (le_max_left B 0)
      have hT : 1 + t ^ 2 ≤ 1 + T ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
      rw [← div_eq_mul_inv, le_div_iff₀ hpos]
      calc ‖F t‖ * (1 + t ^ 2) ≤ max B 0 * (1 + T ^ 2) :=
            mul_le_mul this hT hpos.le (le_max_right _ _)
        _ ≤ M := le_max_left _ _
    · have ht2 : 1 ≤ t ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
      have := hfar t h1.le
      rw [← div_eq_mul_inv, le_div_iff₀ hpos]
      have ht0 : 0 < t ^ 2 := by linarith
      calc ‖F t‖ * (1 + t ^ 2) ≤ K * 4 / t ^ 2 * (1 + t ^ 2) := by gcongr
        _ ≤ K * 8 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ ht0]; nlinarith
        _ ≤ M := le_max_right _ _
  exact (integrable_inv_one_add_sq.const_mul M).mono' hFc.aestronglyMeasurable
    (ae_of_all _ hglob)


lemma phi0_contDiffOn2 (z : R2) :
    ContDiffOn ℝ 2 (fun x' : R2 => Phi 0 x' z) {x | x ≠ z} := by
  intro x hx
  have hx' : x - z ≠ 0 := sub_ne_zero.mpr hx
  have hn : ContDiffAt ℝ 2 (fun x' : R2 => ‖x' - z‖) x :=
    (contDiffAt_norm ℝ hx').comp x ((contDiffAt_id).sub contDiffAt_const)
  have hpos : 0 < ‖x - z‖ := norm_pos_iff.mpr hx'
  have hinv : ContDiffAt ℝ 2 (fun x' : R2 => 1 / ‖x' - z‖) x := by
    have := (contDiffAt_inv ℝ hpos.ne').comp x hn
    simpa [one_div, Function.comp_def] using this
  have hlog : ContDiffAt ℝ 2 (fun x' : R2 => Real.log (1 / ‖x' - z‖)) x :=
    (Real.contDiffAt_log.mpr (by positivity)).comp x hinv
  have hreal : ContDiffAt ℝ 2
      (fun x' : R2 => 1 / (2 * Real.pi) * Real.log (1 / ‖x' - z‖)) x :=
    contDiffAt_const.mul hlog
  have hc : ContDiffAt ℝ 2
      (fun x' : R2 => ((1 / (2 * Real.pi) * Real.log (1 / ‖x' - z‖) : ℝ) : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x hreal
  simpa [Phi] using hc.contDiffWithinAt

lemma phi_contDiffOn2 (k : ℝ) (hk : 0 ≤ k) (z : R2) :
    ContDiffOn ℝ 2 (fun x => Phi k x z) {x | x ≠ z} := by
  have hs : ContDiff ℝ 2 (fun x : R2 => x - z) := contDiff_id.sub contDiff_const
  have haF : ContDiff ℝ 2 (aF k) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_PJ.comp (contDiff_tq k))
  have h1 : ContDiffOn ℝ 2 (fun x => aF k (x - z) * Phi 0 x z + bG k (x - z)) {x | x ≠ z} :=
    ((haF.comp hs).contDiffOn.mul (phi0_contDiffOn2 z)).add ((contDiff_bG k).comp hs).contDiffOn
  exact h1.congr fun x hx => phi_decomp' k hk x z hx

theorem dcd (k : ℝ) (hk : 0 ≤ k) (z ν : R2) :
    ContDiffOn ℝ 1 (dipoleSource k z ν) {x | x ≠ z} := by
  have hU : IsOpen {x : R2 | x ≠ z} := isOpen_ne
  have h := (phi_contDiffOn2 k hk z).fderiv_of_isOpen hU (m := 1) (by norm_num)
  exact h.clm_apply contDiffOn_const


lemma phi0_contDiffOn3 (z : R2) :
    ContDiffOn ℝ 3 (fun x' : R2 => Phi 0 x' z) {x | x ≠ z} := by
  intro x hx
  have hx' : x - z ≠ 0 := sub_ne_zero.mpr hx
  have hn : ContDiffAt ℝ 3 (fun x' : R2 => ‖x' - z‖) x :=
    (contDiffAt_norm ℝ hx').comp x ((contDiffAt_id).sub contDiffAt_const)
  have hpos : 0 < ‖x - z‖ := norm_pos_iff.mpr hx'
  have hinv : ContDiffAt ℝ 3 (fun x' : R2 => 1 / ‖x' - z‖) x := by
    have := (contDiffAt_inv ℝ hpos.ne').comp x hn
    simpa [one_div, Function.comp_def] using this
  have hlog : ContDiffAt ℝ 3 (fun x' : R2 => Real.log (1 / ‖x' - z‖)) x :=
    (Real.contDiffAt_log.mpr (by positivity)).comp x hinv
  have hreal : ContDiffAt ℝ 3
      (fun x' : R2 => 1 / (2 * Real.pi) * Real.log (1 / ‖x' - z‖)) x :=
    contDiffAt_const.mul hlog
  have hc : ContDiffAt ℝ 3
      (fun x' : R2 => ((1 / (2 * Real.pi) * Real.log (1 / ‖x' - z‖) : ℝ) : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x hreal
  simpa [Phi] using hc.contDiffWithinAt

lemma phi_contDiffOn3 (k : ℝ) (hk : 0 ≤ k) (z : R2) :
    ContDiffOn ℝ 3 (fun x => Phi k x z) {x | x ≠ z} := by
  have hs : ContDiff ℝ 3 (fun x : R2 => x - z) := contDiff_id.sub contDiff_const
  have haF : ContDiff ℝ 3 (aF k) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_PJ.comp (contDiff_tq k))
  have h1 : ContDiffOn ℝ 3 (fun x => aF k (x - z) * Phi 0 x z + bG k (x - z)) {x | x ≠ z} :=
    ((haF.comp hs).contDiffOn.mul (phi0_contDiffOn3 z)).add ((contDiff_bG k).comp hs).contDiffOn
  exact h1.congr fun x hx => phi_decomp' k hk x z hx

/-- derivative of a CLM-valued function evaluated at a fixed vector -/
lemma fderiv_apply_vec {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (F : R2 → (R2 →L[ℝ] G)) (v x a : R2) (hF : DifferentiableAt ℝ F x) :
    fderiv ℝ (fun y => F y v) x a = fderiv ℝ F x a v := by
  have h := ((ContinuousLinearMap.apply ℝ G v).hasFDerivAt.comp x hF.hasFDerivAt).fderiv
  have e : (fun y => F y v) = (ContinuousLinearMap.apply ℝ G v) ∘ F := by
    funext y; rfl
  rw [e, h]
  rfl

lemma diff_apply_vec {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (F : R2 → (R2 →L[ℝ] G)) (v x : R2) (hF : DifferentiableAt ℝ F x) :
    DifferentiableAt ℝ (fun y => F y v) x :=
  hF.clm_apply (differentiableAt_const v)

lemma hasFDerivAt_apply_vec {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (F : R2 → (R2 →L[ℝ] G)) (F' : R2 →L[ℝ] (R2 →L[ℝ] G)) (v x : R2) (hF : HasFDerivAt F F' x) :
    HasFDerivAt (fun y => F y v) ((ContinuousLinearMap.apply ℝ G v).comp F') x := by
  have := (ContinuousLinearMap.apply ℝ G v).hasFDerivAt.comp x hF
  exact this

lemma lap_formula (g : R2 → ℂ) (y : R2) :
    Laplacian.laplacian g y = ∑ i, fderiv ℝ (fderiv ℝ g) y (stdOrthonormalBasis ℝ R2 i)
      (stdOrthonormalBasis ℝ R2 i) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply]
  rfl

lemma helmholtz_dir (f : R2 → ℂ) (U : Set R2) (hU : IsOpen U) (hf : ContDiffOn ℝ 3 f U)
    (κ : ℂ) (hH : ∀ y ∈ U, Laplacian.laplacian f y + κ * f y = 0) (ν : R2) :
    ∀ x ∈ U, Laplacian.laplacian (fun y => fderiv ℝ f y ν) x + κ * fderiv ℝ f x ν = 0 := by
  intro x hx
  set D := fderiv ℝ f
  set D2 := fderiv ℝ D
  set D3 := fderiv ℝ D2
  set b := stdOrthonormalBasis ℝ R2
  have hc : ∀ y ∈ U, ContDiffAt ℝ 3 f y := fun y hy => (hf y hy).contDiffAt (hU.mem_nhds hy)
  have hD2c : ∀ y ∈ U, ContDiffAt ℝ 2 D y := fun y hy => (hc y hy).fderiv_right (by norm_num)
  have hDd : ∀ y ∈ U, DifferentiableAt ℝ D y := fun y hy =>
    (hD2c y hy).differentiableAt (by norm_num)
  have hD2d : ∀ y ∈ U, DifferentiableAt ℝ D2 y := fun y hy =>
    ((hD2c y hy).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hev : ∀ᶠ y in 𝓝 x, y ∈ U := hU.mem_nhds hx
  -- symmetry of `D3`
  have sym1 : ∀ a c e : R2, D3 x a c e = D3 x c a e := fun a c e => by
    have := ((hD2c x hx).isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField])) a c
    exact congrArg (fun L => L e) this
  have sym2 : ∀ a c e : R2, D3 x a c e = D3 x a e c := fun a c e => by
    have hfun : (fun y => D2 y c e) =ᶠ[𝓝 x] fun y => D2 y e c := by
      filter_upwards [hev] with y hy
      exact ((hc y hy).isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; norm_num)) c e
    have h1 := fderiv_apply_vec (fun y => D2 y c) e x a
      (diff_apply_vec D2 c x (hD2d x hx))
    have h2 := fderiv_apply_vec (fun y => D2 y e) c x a
      (diff_apply_vec D2 e x (hD2d x hx))
    have h3 := fderiv_apply_vec D2 c x a (hD2d x hx)
    have h4 := fderiv_apply_vec D2 e x a (hD2d x hx)
    rw [hfun.fderiv_eq, h2, h4] at h1
    rw [h3] at h1
    exact h1.symm
  -- the Laplacian of the directional derivative
  set g : R2 → ℂ := fun y => D y ν
  have hgD : ∀ y ∈ U, ∀ c, fderiv ℝ g y c = D2 y c ν := fun y hy c =>
    fderiv_apply_vec D ν y c (hDd y hy)
  set H : R2 → (R2 →L[ℝ] ℂ) := fun y => (ContinuousLinearMap.apply ℝ ℂ ν).comp (D2 y)
  have hgH : fderiv ℝ g =ᶠ[𝓝 x] H := by
    filter_upwards [hev] with y hy
    ext c
    rw [hgD y hy c]
    rfl
  have hHd : DifferentiableAt ℝ H x :=
    (differentiableAt_const _).clm_comp (hD2d x hx)
  have hlap : Laplacian.laplacian g x = ∑ i, D3 x (b i) (b i) ν := by
    rw [lap_formula, hgH.fderiv_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← fderiv_apply_vec H (b i) x (b i) hHd]
    have e : (fun y => H y (b i)) = fun y => D2 y (b i) ν := by funext y; rfl
    rw [e, fderiv_apply_vec (fun y => D2 y (b i)) ν x (b i)
      (diff_apply_vec D2 (b i) x (hD2d x hx)),
      fderiv_apply_vec D2 (b i) x (b i) (hD2d x hx)]
  -- the derivative of the Laplacian of `f`
  have hLf : ∀ y, Laplacian.laplacian f y = ∑ i, D2 y (b i) (b i) := fun y => lap_formula f y
  have hderL : HasFDerivAt (fun y => ∑ i, D2 y (b i) (b i))
      (∑ i, (ContinuousLinearMap.apply ℝ ℂ (b i)).comp
        ((ContinuousLinearMap.apply ℝ (R2 →L[ℝ] ℂ) (b i)).comp (D3 x))) x := by
    refine HasFDerivAt.fun_sum fun i _ => ?_
    exact hasFDerivAt_apply_vec (fun y => D2 y (b i)) _ (b i) x
      (hasFDerivAt_apply_vec D2 (D3 x) (b i) x (hD2d x hx).hasFDerivAt)
  have hderK : HasFDerivAt (fun y => ∑ i, D2 y (b i) (b i)) (-κ • D x) x := by
    have h0 : HasFDerivAt (fun y => -κ * f y) (-κ • D x) x :=
      ((hc x hx).differentiableAt (by norm_num)).hasFDerivAt.const_mul (-κ)
    refine h0.congr_of_eventuallyEq ?_
    filter_upwards [hev] with y hy
    rw [← hLf y]
    linear_combination hH y hy
  have hval := congrArg (fun L => L ν) (hderL.unique hderK)
  simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.coe_comp',
    Function.comp_apply, ContinuousLinearMap.apply_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul] at hval
  show Laplacian.laplacian g x + κ * D x ν = 0
  rw [hlap]
  have hs : ∑ i, D3 x (b i) (b i) ν = ∑ i, D3 x ν (b i) (b i) :=
    Finset.sum_congr rfl fun i _ => by rw [sym2, sym1, sym2]
  rw [hs, hval]
  ring

theorem dh (k : ℝ) (hk : 0 ≤ k) (z ν : R2) :
    IsHelmholtzOn {x | x ≠ z} k (dipoleSource k z ν) := by
  intro x hx
  exact helmholtz_dir (fun x => Phi k x z) {x | x ≠ z} isOpen_ne (phi_contDiffOn3 k hk z)
    ((k : ℂ) ^ 2) (fun y hy => phi_helmholtz k hk z y hy) ν x hx


noncomputable def Qp2 (k : ℝ) (t : ℝ) : ℂ := deriv (Qp1 k) t

lemma hasDerivAt_Qp1 (k t : ℝ) (ht : 0 < t) : HasDerivAt (Qp1 k) (Qp2 k t) t := by
  have h1 := (R1t_diff (k ^ 2 / 4) t ht)
  have h2 := (J1t_diff (k ^ 2 / 4) t)
  have : DifferentiableAt ℝ (Qp1 k) t := by
    unfold Qp1
    exact (Complex.ofRealCLM.differentiableAt.comp t h1).add
      ((differentiableAt_const _).mul (Complex.ofRealCLM.differentiableAt.comp t h2))
  exact this.hasDerivAt

lemma ode_Qp (k t : ℝ) (ht : 0 < t) : Qp1 k t + t * Qp2 k t = -((k ^ 2 / 4 : ℝ) : ℂ) * Qp k t := by
  have hR := (ode_Rt (k ^ 2 / 4) t ht).ofReal_comp
  have hJ := (ode_Jt (k ^ 2 / 4) t).ofReal_comp
  set c : ℂ := Complex.I / 4 -
    (((Real.log (k / 2) + Real.eulerMascheroniConstant) / (2 * Real.pi) : ℝ) : ℂ)
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Qp1 k t)
      (((-(k ^ 2 / 4) * Rt (k ^ 2 / 4) t : ℝ) : ℂ) + c * ((-(k ^ 2 / 4) * Jt (k ^ 2 / 4) t : ℝ) : ℂ)) t := by
    have := hR.add (hJ.const_mul c)
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    simp only [Qp1, c, Pi.add_apply]; push_cast; ring
  have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) * Qp1 k t) (1 * Qp1 k t + (t : ℂ) * Qp2 k t) t :=
    ((hasDerivAt_id t).ofReal_comp).mul (hasDerivAt_Qp1 k t ht) |>.congr_deriv (by simp)
  have := h2.unique h1
  rw [one_mul] at this
  rw [this]
  simp only [Qp, c]; push_cast; ring

/-- the gradient of `Φ(·,z)` through the profile -/
lemma hasFDerivAt_phi_Qp (k : ℝ) (hk : 0 < k) (z x : R2) (hx : x ≠ z) :
    HasFDerivAt (fun y => Phi k y z)
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Qp1 k (‖x - z‖ ^ 2))).comp
        (2 • innerSL ℝ (x - z))) x := by
  have hloc : (fun y' => Phi k y' z) =ᶠ[𝓝 x] fun y' => Qp k (‖y' - z‖ ^ 2) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with w hw
    exact phi_eq_Qp k hk w z hw
  have hN : HasFDerivAt (fun y' : R2 => ‖y' - z‖ ^ 2) (2 • innerSL ℝ (x - z)) x :=
    (((hasFDerivAt_id x).sub_const z).norm_sq).congr_fderiv (by ext v; simp)
  have hxz : 0 < ‖x - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hPx : HasDerivAt (Qp k) (Qp1 k (‖x - z‖ ^ 2)) ((fun y' : R2 => ‖y' - z‖ ^ 2) x) :=
    hasDerivAt_Qp k _ (by positivity)
  have hF0 := hPx.hasFDerivAt.comp x hN
  have hF : HasFDerivAt (fun y' => Qp k (‖y' - z‖ ^ 2))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Qp1 k (‖x - z‖ ^ 2))).comp
        (2 • innerSL ℝ (x - z))) x := hF0
  exact hF.congr_of_eventuallyEq hloc

lemma fderiv_phi_apply (k : ℝ) (hk : 0 < k) (z x : R2) (hx : x ≠ z) (u : R2) :
    fderiv ℝ (fun y => Phi k y z) x u = ((2 * inner ℝ (x - z) u : ℝ) : ℂ) * Qp1 k (‖x - z‖ ^ 2) := by
  rw [(hasFDerivAt_phi_Qp k hk z x hx).fderiv]
  simp [inner_sub_left]; ring

lemma dip_eq (k : ℝ) (hk : 0 < k) (z y : R2) (hy : y ≠ z) :
    dipoleSource k z (pt 0 1) y = (2 * inner ℝ (pt 0 1) (y - z)) • Qp1 k (‖y - z‖ ^ 2) := by
  unfold dipoleSource
  rw [fderiv_phi_apply k hk z y hy, real_inner_comm, Complex.real_smul]

lemma hasFDerivAt_dipD (k : ℝ) (z x : R2) (hx : x ≠ z) :
    HasFDerivAt (fun y => (2 * inner ℝ (pt 0 1) (y - z)) • Qp1 k (‖y - z‖ ^ 2))
      ((2 * inner ℝ (pt 0 1) (x - z)) •
          ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Qp2 k (‖x - z‖ ^ 2))).comp
            (2 • innerSL ℝ (x - z))) +
        ((2 : ℝ) • (innerSL ℝ (pt 0 1 : R2))).smulRight (Qp1 k (‖x - z‖ ^ 2))) x := by
  have hxz : 0 < ‖x - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hN : HasFDerivAt (fun y' : R2 => ‖y' - z‖ ^ 2) (2 • innerSL ℝ (x - z)) x :=
    (((hasFDerivAt_id x).sub_const z).norm_sq).congr_fderiv (by ext v; simp)
  have hP := (hasDerivAt_Qp1 k _ (by positivity : (0 : ℝ) < ‖x - z‖ ^ 2)).hasFDerivAt.comp x hN
  have hc : HasFDerivAt (fun y : R2 => 2 * inner ℝ (pt 0 1 : R2) (y - z))
      ((2 : ℝ) • (innerSL ℝ (pt 0 1 : R2))) x := by
    exact (((innerSL ℝ (pt 0 1 : R2)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const z)).const_mul 2).congr_fderiv (by ext u; simp)
  exact hc.smul hP

lemma fderiv_dip_apply (k : ℝ) (hk : 0 < k) (z x : R2) (hx : x ≠ z) (u : R2) :
    fderiv ℝ (dipoleSource k z (pt 0 1)) x u =
      (2 * inner ℝ (pt 0 1) (x - z)) • (Qp2 k (‖x - z‖ ^ 2) * ((2 * inner ℝ (x - z) u : ℝ) : ℂ)) +
        (2 * inner ℝ (pt 0 1 : R2) u) • Qp1 k (‖x - z‖ ^ 2) := by
  have hev : dipoleSource k z (pt 0 1) =ᶠ[𝓝 x]
      fun y => (2 * inner ℝ (pt 0 1) (y - z)) • Qp1 k (‖y - z‖ ^ 2) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy using dip_eq k hk z y hy
  rw [hev.fderiv_eq, (hasFDerivAt_dipD k z x hx).fderiv]
  simp
  left; rw [inner_sub_left]; push_cast; ring

lemma inner_e2_le (w : R2) : |inner ℝ (pt 0 1 : R2) w| ≤ ‖w‖ := by
  have h1 : ‖(pt 0 1 : R2)‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [pt]
  have := abs_real_inner_le_norm (pt 0 1 : R2) w
  rwa [h1, one_mul] at this

theorem dip_sommerfeld (k : ℝ) (hk : 0 < k) :
    ∃ C : ℝ, ∀ z x : R2, 1 ≤ ‖x - z‖ →
      ‖dipoleSource k z (pt 0 1) x‖ ≤ C * ‖x - z‖ ^ (-(1 / 2 : ℝ)) ∧
      ‖fderiv ℝ (dipoleSource k z (pt 0 1)) x‖ ≤ C * ‖x - z‖ ^ (-(1 / 2 : ℝ)) ∧
      ‖fderiv ℝ (dipoleSource k z (pt 0 1)) x (‖x - z‖⁻¹ • (x - z)) -
          Complex.I * k * dipoleSource k z (pt 0 1) x‖ ≤ C * ‖x - z‖ ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C0, hC0⟩ := phi_decay k hk
  obtain ⟨C1, hC1⟩ := Qp1_bound k hk
  obtain ⟨Cs, hCs⟩ := phi_sommerfeld k hk
  refine ⟨6 * |C1| + k ^ 2 * |C0| + k * |Cs| + 1, fun z x hx => ?_⟩
  set r := ‖x - z‖ with hr
  have hr0 : 0 < r := by linarith
  have hxz : x ≠ z := fun h => by rw [hr, h, sub_self, norm_zero] at hx; linarith
  set a := r ^ (-(1 / 2 : ℝ)) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos hr0 _
  have ha1 : a ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num)
  have ha2 : a ^ 2 * r = 1 := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le]; norm_num
    rw [Real.rpow_neg_one]; field_simp
  have ha3 : r ^ (-(3 / 2 : ℝ)) = a ^ 3 := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le]; norm_num
  have hρ3 : (r ^ 2) ^ (-(3 / 4 : ℝ)) = a ^ 3 := by
    rw [← ha3, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le]; norm_num
  have hr2 : 1 ≤ r ^ 2 := by nlinarith
  -- profile bounds
  have hQ1 : ‖Qp1 k (r ^ 2)‖ ≤ |C1| * a ^ 3 := by
    have := hC1 (r ^ 2) hr2; rw [hρ3] at this
    exact this.trans (by gcongr; exact le_abs_self C1)
  have hQ0 : ‖Qp k (r ^ 2)‖ ≤ |C0| * a := by
    have := (hC0 z x hx).1
    rw [phi_eq_Qp k hk x z hxz] at this
    exact this.trans (by gcongr; exact le_abs_self C0)
  have hode := ode_Qp k (r ^ 2) (by positivity)
  have hQ2 : r ^ 2 * ‖Qp2 k (r ^ 2)‖ ≤ k ^ 2 / 4 * (|C0| * a) + |C1| * a ^ 3 := by
    have e : ((r ^ 2 : ℝ) : ℂ) * Qp2 k (r ^ 2) = -((k ^ 2 / 4 : ℝ) : ℂ) * Qp k (r ^ 2) - Qp1 k (r ^ 2) := by
      linear_combination hode
    have := congrArg norm e
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at this
    rw [this]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    gcongr
  have hcz := inner_e2_le (x - z)
  have hdip : dipoleSource k z (pt 0 1) x = (2 * inner ℝ (pt 0 1) (x - z)) • Qp1 k (r ^ 2) :=
    dip_eq k hk z x hxz
  have hC1a : 0 ≤ |C1| := abs_nonneg _
  have hC0a : 0 ≤ |C0| := abs_nonneg _
  have hCsa : 0 ≤ |Cs| := abs_nonneg _
  refine ⟨?_, ?_, ?_⟩
  · rw [hdip, norm_smul, Real.norm_eq_abs, abs_mul, abs_two]
    calc 2 * |inner ℝ (pt 0 1) (x - z)| * ‖Qp1 k (r ^ 2)‖ ≤ 2 * r * (|C1| * a ^ 3) := by gcongr
      _ = 2 * |C1| * a * (a ^ 2 * r) := by ring
      _ ≤ (6 * |C1| + k ^ 2 * |C0| + k * |Cs| + 1) * a := by
          rw [ha2]
          have : 0 ≤ (4 * |C1| + k ^ 2 * |C0| + k * |Cs| + 1) * a := by positivity
          nlinarith
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    rw [fderiv_dip_apply k hk z x hxz u]
    have hu := inner_e2_le u
    have hxu : |inner ℝ (x - z) u| ≤ r * ‖u‖ := by
      have := abs_real_inner_le_norm (x - z) u; rwa [← hr] at this
    have hu0 := norm_nonneg u
    rw [show ‖x - z‖ = r from rfl]
    refine (norm_add_le _ _).trans ?_
    have t1 : ‖(2 * inner ℝ (pt 0 1 : R2) (x - z)) • (Qp2 k (r ^ 2) * ((2 * inner ℝ (x - z) u : ℝ) : ℂ))‖
        = 2 * |inner ℝ (pt 0 1 : R2) (x - z)| * (‖Qp2 k (r ^ 2)‖ * (2 * |inner ℝ (x - z) u|)) := by
      simp only [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_two]
    have t2 : ‖(2 * inner ℝ (pt 0 1 : R2) u) • Qp1 k (r ^ 2)‖
        = 2 * |inner ℝ (pt 0 1 : R2) u| * ‖Qp1 k (r ^ 2)‖ := by
      simp only [norm_smul, norm_mul, Real.norm_eq_abs, abs_two]
    rw [t1, t2]
    have e1 : 2 * |inner ℝ (pt 0 1) (x - z)| * (‖Qp2 k (r ^ 2)‖ * (2 * |inner ℝ (x - z) u|)) ≤
        4 * (r ^ 2 * ‖Qp2 k (r ^ 2)‖) * ‖u‖ := by
      have := norm_nonneg (Qp2 k (r ^ 2))
      calc 2 * |inner ℝ (pt 0 1) (x - z)| * (‖Qp2 k (r ^ 2)‖ * (2 * |inner ℝ (x - z) u|))
          ≤ 2 * r * (‖Qp2 k (r ^ 2)‖ * (2 * (r * ‖u‖))) := by gcongr
        _ = 4 * (r ^ 2 * ‖Qp2 k (r ^ 2)‖) * ‖u‖ := by ring
    have e2 : 2 * |inner ℝ (pt 0 1) u| * ‖Qp1 k (r ^ 2)‖ ≤ 2 * ‖u‖ * (|C1| * a ^ 3) := by gcongr
    have ha3a : a ^ 3 ≤ a := by nlinarith
    have : 4 * (r ^ 2 * ‖Qp2 k (r ^ 2)‖) * ‖u‖ ≤ 4 * (k ^ 2 / 4 * (|C0| * a) + |C1| * a ^ 3) * ‖u‖ := by
      gcongr
    nlinarith [mul_nonneg hC1a hu0, mul_nonneg (mul_nonneg hC1a hu0) ha0.le, mul_nonneg hCsa hu0,
      mul_nonneg (mul_nonneg hCsa hu0) ha0.le, mul_nonneg hu0 ha0.le, sq_nonneg k,
      mul_nonneg (mul_nonneg hC0a hu0) ha0.le, mul_nonneg hk.le hCsa]
  · set u : R2 := r⁻¹ • (x - z) with hu
    set p : ℝ := inner ℝ (pt 0 1 : R2) (x - z) with hp
    have hxu : inner ℝ (x - z) u = r := by
      rw [hu, inner_smul_right, real_inner_self_eq_norm_sq, ← hr]; field_simp
    have hpu : inner ℝ (pt 0 1 : R2) u = p / r := by
      rw [hu, inner_smul_right, ← hp]; field_simp
    have hS := hCs z x hx
    rw [show ‖x - z‖ = r from rfl, ← hu, ha3] at hS
    have hSv : fderiv ℝ (fun x' => Phi k x' z) x u - Complex.I * k * Phi k x z =
        ((2 * r : ℝ) : ℂ) * Qp1 k (r ^ 2) - Complex.I * k * Qp k (r ^ 2) := by
      rw [fderiv_phi_apply k hk z x hxz u, phi_eq_Qp k hk x z hxz, show ‖x - z‖ = r from rfl, hxu]
    rw [hSv] at hS
    rw [ha3, fderiv_dip_apply k hk z x hxz u, hdip, show ‖x - z‖ = r from rfl, hxu, hpu]
    have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    have hode' : Qp1 k (r ^ 2) + ((r : ℂ)) ^ 2 * Qp2 k (r ^ 2) = -((k : ℂ) ^ 2 / 4) * Qp k (r ^ 2) := by
      have := hode; push_cast at this ⊢; exact this
    have hid : (2 * p) • (Qp2 k (r ^ 2) * ((2 * r : ℝ) : ℂ)) + (2 * (p / r)) • Qp1 k (r ^ 2) -
        Complex.I * k * ((2 * p) • Qp1 k (r ^ 2)) =
        -(((2 * (p / r)) : ℝ) : ℂ) * Qp1 k (r ^ 2) - Complex.I * k * (((p / r) : ℝ) : ℂ) *
          (((2 * r : ℝ) : ℂ) * Qp1 k (r ^ 2) - Complex.I * k * Qp k (r ^ 2)) := by
      have hRinv : (r : ℂ) * (r : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hrc
      simp only [Complex.real_smul]
      push_cast
      simp only [div_eq_mul_inv]
      linear_combination (4 * (p : ℂ) * (r : ℂ)⁻¹) * hode' +
        (2 * Complex.I * k * (p : ℂ) * Qp1 k (r ^ 2) - 4 * (p : ℂ) * Qp2 k (r ^ 2) * (r : ℂ)) * hRinv +
        (-(k : ℂ) ^ 2 * (p : ℂ) * (r : ℂ)⁻¹ * Qp k (r ^ 2)) * Complex.I_sq
    rw [hid]
    have hc1 : |p / r| ≤ 1 := by
      rw [abs_div, abs_of_pos hr0, div_le_one hr0]; exact hcz
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_mul, norm_neg, Complex.norm_real, Complex.norm_I, Real.norm_eq_abs, abs_of_pos hk,
      one_mul, abs_mul, abs_two]
    have hS' : ‖((2 * r : ℝ) : ℂ) * Qp1 k (r ^ 2) - Complex.I * k * Qp k (r ^ 2)‖ ≤ |Cs| * a ^ 3 :=
      hS.trans (by gcongr; exact le_abs_self Cs)
    have h3 : 0 ≤ a ^ 3 := by positivity
    calc 2 * |p / r| * ‖Qp1 k (r ^ 2)‖ + k * |p / r| *
          ‖((2 * r : ℝ) : ℂ) * Qp1 k (r ^ 2) - Complex.I * k * Qp k (r ^ 2)‖
        ≤ 2 * 1 * (|C1| * a ^ 3) + k * 1 * (|Cs| * a ^ 3) := by gcongr
      _ ≤ (6 * |C1| + k ^ 2 * |C0| + k * |Cs| + 1) * a ^ 3 := by
          have : 0 ≤ (4 * |C1| + k ^ 2 * |C0| + 1) * a ^ 3 := by positivity
          nlinarith

/-- `Φ` depends only on the distance -/
lemma phi_congr_norm (k : ℝ) (a b c d : R2) (h : ‖a - b‖ = ‖c - d‖) : Phi k a b = Phi k c d := by
  unfold Phi; rw [h]

lemma norm_two_coords (a b c d : R2) (h0 : (a - b) 0 ^ 2 = (c - d) 0 ^ 2)
    (h1 : (a - b) 1 ^ 2 = (c - d) 1 ^ 2) : ‖a - b‖ = ‖c - d‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [h0, h1]

/-- reflected dipole equals the upper dipole kernel -/
lemma dip_reflect (k : ℝ) (hk : 0 < k) (t h0 : ℝ) (y : R2) (hy : y ≠ pt t h0) :
    dipoleSource k (pt t (-h0)) (pt 0 1) (pt (y 0) (-(y 1))) = dPhi_dy2 k y (pt t h0) := by
  set z : R2 := pt t (-h0)
  set yr : R2 := pt (y 0) (-(y 1))
  have hyr : yr ≠ z := by
    intro he; apply hy
    have e0 := congrArg (fun w : R2 => w 0) he
    have e1 := congrArg (fun w : R2 => w 1) he
    simp [yr, z, pt] at e0 e1
    ext i; fin_cases i <;> simp [pt] <;> linarith
  have hD : DifferentiableAt ℝ (fun y' => Phi k y' z) yr := by
    have e1 : (fun y' => Phi k y' z) = fun y' => Phi k y' z := rfl
    exact ((phi_contDiffOn2 k hk.le z).differentiableOn (by norm_num) _ hyr).differentiableAt
      (isOpen_ne.mem_nhds hyr)
  have hL : HasDerivAt (fun s : ℝ => yr + s • (pt 0 1 : R2)) (pt 0 1) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const (pt 0 1 : R2)).const_add yr
    simpa using this
  have h1 := hD.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hL (by simp)
  -- the same function along the line
  have hfun : ((fun y' => Phi k y' z) ∘ fun s : ℝ => yr + s • (pt 0 1 : R2)) =
      fun s => Phi k y (pt t (h0 + s)) := by
    funext s
    simp only [Function.comp_apply]
    apply phi_congr_norm
    apply norm_two_coords <;> simp [yr, z, pt] <;> ring
  rw [hfun] at h1
  have h2 : HasDerivAt (fun r => Phi k y (pt t r)) (fderiv ℝ (fun y' => Phi k y' z) yr (pt 0 1)) h0 := by
    have h1' : HasDerivAt (fun s => Phi k y (pt t (h0 + s)))
        (fderiv ℝ (fun y' => Phi k y' z) yr (pt 0 1)) (h0 - h0) := by rw [sub_self]; exact h1
    have := h1'.comp_sub_const h0 h0
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
    simp
  unfold dPhi_dy2 dipoleSource
  have e0 : (pt t h0 : R2) 0 = t := by simp [pt]
  have e1 : (pt t h0 : R2) 1 = h0 := by simp [pt]
  rw [e0, e1, h2.deriv]

lemma dPhi_reflect (k : ℝ) (x : R2) (s h : ℝ) :
    dPhi_dy2 k (pt (x 0) (-(x 1))) (pt s (-h)) = -dPhi_dy2 k x (pt s h) := by
  unfold dPhi_dy2
  have e0 : (pt s (-h) : R2) 0 = s := by simp [pt]
  have e1 : (pt s (-h) : R2) 1 = -h := by simp [pt]
  have e0' : (pt s h : R2) 0 = s := by simp [pt]
  have e1' : (pt s h : R2) 1 = h := by simp [pt]
  rw [e0, e1, e0', e1']
  have hfun : (fun r => Phi k (pt (x 0) (-(x 1))) (pt s r)) = fun r => Phi k x (pt s (-r)) := by
    funext r; apply phi_congr_norm; apply norm_two_coords <;> simp [pt] <;> ring
  have hc := deriv_comp_neg (f := fun t => Phi k x (pt s t)) (x := -h)
  simp only [neg_neg] at hc
  rw [hfun, hc]

/-- the reproducing identity of the upward kernel -/
theorem kernel_upper (k : ℝ) (hk : 0 < k) (t h0 h : ℝ) (hh : h0 < h) (x : R2) (hx : h < x 1) :
    dPhi_dy2 k x (pt t h0) = 2 * ∫ s, dPhi_dy2 k x (pt s h) * dPhi_dy2 k (pt s h) (pt t h0) := by
  set z : R2 := pt t (-h0) with hz
  set w := dipoleSource k z (pt 0 1) with hw
  have hz1 : z 1 = -h0 := by simp [z, pt]
  have hsub : {y : R2 | y 1 < z 1} ⊆ {y | y ≠ z} := fun y hy he => by
    simp only [mem_setOf_eq] at hy; rw [he] at hy; exact lt_irrefl _ hy
  have hv : ContDiffOn ℝ 2 w {y | y 1 < z 1} :=
    (((phi_contDiffOn3 k hk.le z).fderiv_of_isOpen isOpen_ne (m := 2) (by norm_num)).clm_apply
      contDiffOn_const).mono hsub
  have hH : IsHelmholtzOn {y | y 1 < z 1} k w := fun y hy => dh k hk.le z (pt 0 1) y (hsub hy)
  obtain ⟨C, hC⟩ := dip_sommerfeld k hk
  have hrep := halfplane_dprc_of_sommerfeld k hk (-h) z (by rw [hz1]; linarith) w hv hH
    ⟨C, fun y _ hy => hC z y hy⟩ (pt (x 0) (-(x 1))) (by show (pt (x 0) (-(x 1))) 1 < -h; simp [pt]; linarith)
  have hxy : x ≠ pt t h0 := fun he => by
    have := congrArg (fun w : R2 => w 1) he; simp [pt] at this; linarith
  rw [← dip_reflect k hk t h0 x hxy]
  rw [show dipoleSource k (pt t (-h0)) (pt 0 1) (pt (x 0) (-(x 1))) = w (pt (x 0) (-(x 1))) from rfl, hrep]
  have hint : ∀ s, dPhi_dy2 k (pt (x 0) (-(x 1))) (pt s (-h)) * w (pt s (-h)) =
      -(dPhi_dy2 k x (pt s h) * dPhi_dy2 k (pt s h) (pt t h0)) := fun s => by
    rw [dPhi_reflect]
    have hs : pt s h ≠ pt t h0 := fun he => by
      have := congrArg (fun w : R2 => w 1) he; simp [pt] at this; linarith
    have := dip_reflect k hk t h0 (pt s h) hs
    have e : pt ((pt s h : R2) 0) (-((pt s h : R2) 1)) = pt s (-h) := by simp [pt]
    rw [e] at this
    rw [hw, this]; ring
  simp_rw [hint, integral_neg]; ring

lemma Qp1_contOn (k : ℝ) : ContinuousOn (Qp1 k) (Ioi 0) := by
  intro t ht
  have ht0 : 0 < t := ht
  refine ContinuousAt.continuousWithinAt ?_
  have h1 := (R1t_diff (k ^ 2 / 4) t ht0).continuousAt
  have h2 := (J1t_diff (k ^ 2 / 4) t).continuousAt
  exact (Complex.continuous_ofReal.continuousAt.comp h1).add
    (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp h2))

/-- the upward kernel, explicitly -/
lemma Kup_eq (k : ℝ) (hk : 0 < k) (y : R2) (t h0 : ℝ) (hy : h0 < y 1) :
    dPhi_dy2 k y (pt t h0) = -(2 * ((y 1 - h0 : ℝ) : ℂ) * Qp1 k ((y 0 - t) ^ 2 + (y 1 - h0) ^ 2)) := by
  have h1 := dPhi_reflect k y t h0
  have h2 := dPhi_dy2_eq k hk (pt (y 0) (-(y 1))) (-h0) t (by simp [pt]; linarith)
  rw [h1] at h2
  have e0 : (pt (y 0) (-(y 1)) : R2) 0 = y 0 := by simp [pt]
  have e1 : (pt (y 0) (-(y 1)) : R2) 1 = -(y 1) := by simp [pt]
  rw [e0, e1] at h2
  have : dPhi_dy2 k y (pt t h0) = -(2 * ((-h0 - -y 1 : ℝ) : ℂ) * Qp1 k ((y 0 - t) ^ 2 + (-y 1 - -h0) ^ 2)) := by
    linear_combination -h2
  rw [this]; congr 3
  · push_cast; ring
  · ring

lemma Qp1_integrable (k : ℝ) (hk : 0 < k) (d : ℝ) (hd : 0 < d) (c : ℝ) :
    Integrable (fun s : ℝ => Qp1 k ((c - s) ^ 2 + d ^ 2)) := by
  obtain ⟨C1, hC1⟩ := Qp1_bound k hk
  have hcont : Continuous (fun s : ℝ => Qp1 k ((c - s) ^ 2 + d ^ 2)) :=
    (Qp1_contOn k).comp_continuous (by fun_prop) (fun s => by
      show (0 : ℝ) < (c - s) ^ 2 + d ^ 2; positivity)
  obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := c - 1) (b := c + 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  have hg : Integrable (fun s : ℝ => (1 + ‖s - c‖) ^ (-(3 / 2 : ℝ))) :=
    (integrable_one_add_norm (E := ℝ) (r := 3 / 2) (by simp; norm_num)).comp_sub_right c
  refine (hg.const_mul (|M0| * 4 + |C1| * 4)).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun s => ?_)
  have hb0 : 0 < 1 + ‖s - c‖ := by positivity
  have hp : 0 < (1 + ‖s - c‖) ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos hb0 _
  by_cases hs : |s - c| ≤ 1
  · have hmem : s ∈ Icc (c - 1) (c + 1) := by
      rw [abs_le] at hs; exact ⟨by linarith, by linarith⟩
    have h1 := hM0 s hmem
    have h2 : (1 / 4 : ℝ) ≤ (1 + ‖s - c‖) ^ (-(3 / 2 : ℝ)) := by
      have hle : 1 + ‖s - c‖ ≤ 2 := by rw [Real.norm_eq_abs]; linarith
      have := Real.rpow_le_rpow_of_nonpos hb0 hle (show -(3 / 2 : ℝ) ≤ 0 by norm_num)
      refine le_trans ?_ this
      rw [show (2 : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / (2 ^ (3 / 2 : ℝ)) by
        rw [Real.rpow_neg (by norm_num), one_div]]
      have : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    calc ‖Qp1 k ((c - s) ^ 2 + d ^ 2)‖ ≤ |M0| := h1.trans (le_abs_self _)
      _ ≤ |M0| * 4 * (1 + ‖s - c‖) ^ (-(3 / 2 : ℝ)) := by nlinarith [abs_nonneg M0]
      _ ≤ (|M0| * 4 + |C1| * 4) * (1 + ‖s - c‖) ^ (-(3 / 2 : ℝ)) := by
          gcongr; linarith [abs_nonneg C1]
  · push_neg at hs
    have hρ : 1 ≤ (c - s) ^ 2 + d ^ 2 := by
      have : 1 ≤ (s - c) ^ 2 := by nlinarith [abs_nonneg (s - c), sq_abs (s - c)]
      nlinarith [sq_nonneg d]
    have h1 := hC1 _ hρ
    -- `ρ^{-3/4} ≤ |s-c|^{-3/2} ≤ 4 (1+|s-c|)^{-3/2}`
    have hsc : 0 < |s - c| := by linarith
    have hA : ((c - s) ^ 2 + d ^ 2) ^ (-(3 / 4 : ℝ)) ≤ |s - c| ^ (-(3 / 2 : ℝ)) := by
      have hle : |s - c| ^ 2 ≤ (c - s) ^ 2 + d ^ 2 := by
        rw [sq_abs]; nlinarith [sq_nonneg d]
      have := Real.rpow_le_rpow_of_nonpos (by positivity) hle (show -(3 / 4 : ℝ) ≤ 0 by norm_num)
      refine this.trans (le_of_eq ?_)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hsc.le]; norm_num
    have hB : |s - c| ^ (-(3 / 2 : ℝ)) ≤ 4 * (1 + ‖s - c‖) ^ (-(3 / 2 : ℝ)) := by
      have hle : 1 + ‖s - c‖ ≤ 2 * |s - c| := by rw [Real.norm_eq_abs]; linarith
      have := Real.rpow_le_rpow_of_nonpos hb0 hle (show -(3 / 2 : ℝ) ≤ 0 by norm_num)
      rw [Real.mul_rpow (by norm_num) hsc.le] at this
      have h2 : (2 : ℝ) ^ (-(3 / 2 : ℝ)) * 4 ≥ 1 := by
        rw [Real.rpow_neg (by norm_num)]
        have : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        rw [ge_iff_le, inv_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
      have hq : 0 ≤ |s - c| ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (abs_nonneg _) _
      nlinarith
    calc ‖Qp1 k ((c - s) ^ 2 + d ^ 2)‖ ≤ C1 * ((c - s) ^ 2 + d ^ 2) ^ (-(3 / 4 : ℝ)) := h1
      _ ≤ |C1| * (4 * (1 + ‖s - c‖) ^ (-(3 / 2 : ℝ))) := by
          have h0 : 0 ≤ ((c - s) ^ 2 + d ^ 2) ^ (-(3 / 4 : ℝ)) := Real.rpow_nonneg (by positivity) _
          calc C1 * ((c - s) ^ 2 + d ^ 2) ^ (-(3 / 4 : ℝ))
              ≤ |C1| * ((c - s) ^ 2 + d ^ 2) ^ (-(3 / 4 : ℝ)) := by gcongr; exact le_abs_self C1
            _ ≤ |C1| * (4 * (1 + ‖s - c‖) ^ (-(3 / 2 : ℝ))) := by gcongr; exact hA.trans hB
      _ ≤ (|M0| * 4 + |C1| * 4) * (1 + ‖s - c‖) ^ (-(3 / 2 : ℝ)) := by
          nlinarith [abs_nonneg M0, abs_nonneg C1]

lemma memLp_top_ae_bound {φ : ℝ → ℂ} (hφ : MemLp φ ⊤ volume) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂volume, ‖φ t‖ ≤ M := by
  refine ⟨(eLpNormEssSup φ volume).toReal, ENNReal.toReal_nonneg, ?_⟩
  have hfin : eLpNormEssSup φ volume ≠ ⊤ := by
    have := hφ.2; rw [eLpNorm_exponent_top] at this; exact this.ne
  filter_upwards [ae_le_eLpNormEssSup (f := φ) (μ := volume)] with t ht
  rw [← ofReal_norm_eq_enorm] at ht
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp ht

set_option maxHeartbeats 1000000 in
/-- raising the height of the UPRC representation: (iii) ⇒ (iv) of Lemma 2.4 -/
theorem uprc_raise (k : ℝ) (hk : 0 < k) (h0 : ℝ) (φ : ℝ → ℂ) (hφ : MemLp φ ⊤ volume) (v : R2 → ℂ)
    (hrep : ∀ x ∈ Uplus h0, v x = 2 * ∫ t, dPhi_dy2 k x (pt t h0) * φ t) (h : ℝ) (hh : h0 < h) :
    ∀ x ∈ Uplus h, v x = 2 * ∫ s, dPhi_dy2 k x (pt s h) * v (pt s h) := by
  intro x hx
  have hx1 : h < x 1 := hx
  set d := h - h0 with hd
  have hd0 : 0 < d := by rw [hd]; linarith
  set A : ℝ → ℂ := fun s => dPhi_dy2 k x (pt s h) with hA
  set B : ℝ → ℝ → ℂ := fun s t => dPhi_dy2 k (pt s h) (pt t h0) with hB
  have hAe : ∀ s, A s = -(2 * ((x 1 - h : ℝ) : ℂ) * Qp1 k ((x 0 - s) ^ 2 + (x 1 - h) ^ 2)) := fun s =>
    Kup_eq k hk x s h hx1
  have hBe : ∀ s t, B s t = -(2 * ((d : ℝ) : ℂ) * Qp1 k ((s - t) ^ 2 + d ^ 2)) := fun s t => by
    have := Kup_eq k hk (pt s h) t h0 (by simp [pt]; linarith)
    simp only [hB]; rw [this]; simp [pt, hd]
  have hQc := Qp1_contOn k
  have hAc : Continuous A := by
    have : Continuous fun s : ℝ => -(2 * ((x 1 - h : ℝ) : ℂ) * Qp1 k ((x 0 - s) ^ 2 + (x 1 - h) ^ 2)) :=
      (continuous_const.mul (hQc.comp_continuous (by fun_prop) fun s => by
        show (0 : ℝ) < _; nlinarith [sq_nonneg (x 0 - s), sq_pos_of_pos (sub_pos.mpr hx1)])).neg
    exact this.congr fun s => (hAe s).symm
  have hBc : Continuous fun p : ℝ × ℝ => B p.1 p.2 := by
    have : Continuous fun p : ℝ × ℝ => -(2 * ((d : ℝ) : ℂ) * Qp1 k ((p.1 - p.2) ^ 2 + d ^ 2)) :=
      (continuous_const.mul (hQc.comp_continuous (by fun_prop) fun p => by
        show (0 : ℝ) < _; positivity)).neg
    exact this.congr fun p => (hBe p.1 p.2).symm
  have hAi : Integrable A := by
    have := (Qp1_integrable k hk (x 1 - h) (by linarith) (x 0)).const_mul (-(2 * ((x 1 - h : ℝ) : ℂ)))
    refine this.congr (Eventually.of_forall fun s => ?_)
    simp only [hAe]; ring
  set g : ℝ → ℝ := fun u => ‖-(2 * ((d : ℝ) : ℂ) * Qp1 k (u ^ 2 + d ^ 2))‖ with hg
  have hgi : Integrable g := by
    have := ((Qp1_integrable k hk d hd0 0).const_mul (-(2 * ((d : ℝ) : ℂ)))).norm
    refine this.congr (Eventually.of_forall fun u => ?_)
    simp [hg]
  have hBi : ∀ s, Integrable (fun t => B s t) := fun s => by
    have := (Qp1_integrable k hk d hd0 s).const_mul (-(2 * ((d : ℝ) : ℂ)))
    refine this.congr (Eventually.of_forall fun t => ?_)
    simp only [hBe]; ring
  set I0 := ∫ u, g u with hI0
  have hBint : ∀ s, ∫ t, ‖B s t‖ = I0 := fun s => by
    have : (fun t => ‖B s t‖) = fun t => g (s - t) := by funext t; simp only [hBe, hg]
    rw [this, integral_sub_left_eq_self (fun u => g u) volume s]
  obtain ⟨M, hM0, hM⟩ := memLp_top_ae_bound hφ
  -- integrability on the product
  set G : ℝ × ℝ → ℂ := fun p => A p.1 * B p.1 p.2 * φ p.2 with hG
  set H : ℝ × ℝ → ℝ := fun p => M * ‖A p.1‖ * ‖B p.1 p.2‖ with hH
  have hHm : AEStronglyMeasurable H (volume.prod volume) :=
    ((continuous_const.mul (hAc.comp continuous_fst).norm).mul hBc.norm).aestronglyMeasurable
  have hHi : Integrable H (volume.prod volume) := by
    rw [integrable_prod_iff hHm]
    refine ⟨Eventually.of_forall fun s => ((hBi s).norm.const_mul (M * ‖A s‖)), ?_⟩
    have : (fun s => ∫ t, ‖H (s, t)‖) = fun s => M * ‖A s‖ * I0 := by
      funext s
      have e : (fun t => ‖H (s, t)‖) = fun t => M * ‖A s‖ * ‖B s t‖ := by
        funext t; simp only [hH, norm_mul, Real.norm_eq_abs, abs_norm, abs_of_nonneg hM0]
      rw [e, integral_const_mul, hBint]
    rw [this]
    exact (hAi.norm.const_mul M).mul_const I0
  have hGm : AEStronglyMeasurable G (volume.prod volume) :=
    ((hAc.comp continuous_fst).aestronglyMeasurable.mul hBc.aestronglyMeasurable).mul
      (hφ.1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hGi : Integrable G (volume.prod volume) := by
    refine hHi.mono' hGm ?_
    have := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := volume)).ae hM
    filter_upwards [this] with p hp
    simp only [hG, hH, norm_mul]
    have := norm_nonneg (A p.1); have := norm_nonneg (B p.1 p.2)
    nlinarith [mul_nonneg (norm_nonneg (A p.1)) (norm_nonneg (B p.1 p.2))]
  -- the computation
  rw [hrep x (show h0 < x 1 by linarith)]
  have hker : ∀ t, dPhi_dy2 k x (pt t h0) * φ t = ∫ s, 2 * G (s, t) := fun t => by
    rw [kernel_upper k hk t h0 h hh x hx1]
    have e : (fun s => 2 * G (s, t)) =
        fun s => (2 * φ t) * (dPhi_dy2 k x (pt s h) * dPhi_dy2 k (pt s h) (pt t h0)) := by
      funext s; simp only [hG, hA, hB]; ring
    rw [e, integral_const_mul]; ring
  simp_rw [hker, integral_const_mul]
  have hswap := integral_integral_swap (f := fun s t => G (s, t)) hGi
  rw [← hswap, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  show 2 * ∫ t, G (s, t) = A s * v (pt s h)
  rw [hrep (pt s h) (by show h0 < (pt s h : R2) 1; simp [pt]; exact hh)]
  have e : (fun t => G (s, t)) = fun t => A s * (dPhi_dy2 k (pt s h) (pt t h0) * φ t) := by
    funext t; simp only [hG, hB]; ring
  rw [e, integral_const_mul]; ring


/-- a uniform bound for the UPRC kernel at bounded heights above the line -/
lemma kernel_L1_uniform (k : ℝ) (hk : 0 < k) (h0 D : ℝ) :
    ∃ B : ℝ, ∀ x : R2, h0 + 1 ≤ x 1 → x 1 ≤ h0 + D →
      Integrable (fun t => dPhi_dy2 k x (pt t h0)) ∧ ∫ t, ‖dPhi_dy2 k x (pt t h0)‖ ≤ B := by
  obtain ⟨C1, hC1⟩ := Qp1_bound k hk
  have hg : Integrable (fun s : ℝ => (1 + ‖s‖) ^ (-(3 / 2 : ℝ))) :=
    integrable_one_add_norm (E := ℝ) (r := 3 / 2) (by simp; norm_num)
  set I := ∫ s : ℝ, (1 + ‖s‖) ^ (-(3 / 2 : ℝ))
  refine ⟨2 * |D| * |C1| * 2 * I, fun x hx1 hx2 => ?_⟩
  set d := x 1 - h0 with hd
  have hd1 : 1 ≤ d := by rw [hd]; linarith
  have hKe : ∀ t, dPhi_dy2 k x (pt t h0) = -(2 * ((d : ℝ) : ℂ) * Qp1 k ((x 0 - t) ^ 2 + d ^ 2)) :=
    fun t => Kup_eq k hk x t h0 (by linarith)
  have hint : Integrable (fun t => dPhi_dy2 k x (pt t h0)) := by
    have := (Qp1_integrable k hk d (by linarith) (x 0)).const_mul (-(2 * ((d : ℝ) : ℂ)))
    exact this.congr (Eventually.of_forall fun t => by simp only [hKe]; ring)
  refine ⟨hint, ?_⟩
  -- pointwise majorant
  have hbd : ∀ t, ‖dPhi_dy2 k x (pt t h0)‖ ≤ 2 * |D| * |C1| * 2 * (1 + ‖t - x 0‖) ^ (-(3 / 2 : ℝ)) := by
    intro t
    have hρ1 : 1 ≤ (x 0 - t) ^ 2 + d ^ 2 := by nlinarith [sq_nonneg (x 0 - t)]
    have hQ := hC1 _ hρ1
    rw [hKe, norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith : (0 : ℝ) < d)]
    rw [show ‖(2 : ℂ)‖ = 2 by norm_num]
    have hdD : d ≤ |D| := by rw [hd]; linarith [le_abs_self D]
    have hb0 : 0 < 1 + ‖t - x 0‖ := by positivity
    -- `ρ ≥ (1+|t-x₀|)²/2`
    have hρ : (1 + ‖t - x 0‖) ^ 2 / 2 ≤ (x 0 - t) ^ 2 + d ^ 2 := by
      rw [Real.norm_eq_abs]
      nlinarith [sq_abs (t - x 0), sq_nonneg (|t - x 0| - 1), abs_nonneg (t - x 0)]
    have hp1 : ((x 0 - t) ^ 2 + d ^ 2) ^ (-(3 / 4 : ℝ)) ≤ 2 * (1 + ‖t - x 0‖) ^ (-(3 / 2 : ℝ)) := by
      have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hρ (show -(3 / 4 : ℝ) ≤ 0 by norm_num)
      have h2 : ((1 + ‖t - x 0‖) ^ 2 / 2) ^ (-(3 / 4 : ℝ)) =
          (1 + ‖t - x 0‖) ^ (-(3 / 2 : ℝ)) * ((2 : ℝ) ^ (-(3 / 4 : ℝ)))⁻¹ := by
        rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_natCast,
          ← Real.rpow_mul hb0.le, div_eq_mul_inv]
        norm_num
      have h3 : ((2 : ℝ) ^ (-(3 / 4 : ℝ)))⁻¹ ≤ 2 := by
        rw [Real.rpow_neg (by norm_num), inv_inv]
        calc (2 : ℝ) ^ (3 / 4 : ℝ) ≤ 2 ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := by norm_num
      have hq : 0 ≤ (1 + ‖t - x 0‖) ^ (-(3 / 2 : ℝ)) := by positivity
      rw [h2] at h1
      nlinarith
    have hC1a := abs_nonneg C1
    calc 2 * d * ‖Qp1 k ((x 0 - t) ^ 2 + d ^ 2)‖
        ≤ 2 * d * (|C1| * ((x 0 - t) ^ 2 + d ^ 2) ^ (-(3 / 4 : ℝ))) := by
          gcongr; exact hQ.trans (by gcongr; exact le_abs_self C1)
      _ ≤ 2 * |D| * (|C1| * (2 * (1 + ‖t - x 0‖) ^ (-(3 / 2 : ℝ)))) := by gcongr
      _ = 2 * |D| * |C1| * 2 * (1 + ‖t - x 0‖) ^ (-(3 / 2 : ℝ)) := by ring
  have hmaj : Integrable (fun t => 2 * |D| * |C1| * 2 * (1 + ‖t - x 0‖) ^ (-(3 / 2 : ℝ))) :=
    (hg.comp_sub_right (x 0)).const_mul _
  calc ∫ t, ‖dPhi_dy2 k x (pt t h0)‖
      ≤ ∫ t, 2 * |D| * |C1| * 2 * (1 + ‖t - x 0‖) ^ (-(3 / 2 : ℝ)) :=
        integral_mono hint.norm hmaj hbd
    _ = 2 * |D| * |C1| * 2 * I := by
        rw [integral_const_mul]
        congr 1
        exact integral_sub_right_eq_self (fun s => (1 + ‖s‖) ^ (-(3 / 2 : ℝ))) (x 0)



/-- the reflection `(x₁, x₂) ↦ (x₁, -x₂)` -/
noncomputable def sig (x : R2) : R2 := pt (x 0) (-(x 1))

lemma sig_sig (x : R2) : sig (sig x) = x := by
  ext i; fin_cases i <;> simp [sig, pt]

lemma sig_pt (t h : ℝ) : sig (pt t h) = pt t (-h) := by simp [sig, pt]

lemma K_sig (k : ℝ) (y : R2) (t h : ℝ) :
    dPhi_dy2 k (sig y) (pt t h) = -dPhi_dy2 k y (pt t (-h)) := by
  have := dPhi_reflect k y t (-h)
  rw [neg_neg] at this
  exact this

/-- lowering the height of a DPRC representation, by reflection of `uprc_raise` -/
theorem dprc_raise (k : ℝ) (hk : 0 < k) (h0 : ℝ) (φ : ℝ → ℂ) (hφ : MemLp φ ⊤ volume) (v : R2 → ℂ)
    (hrep : ∀ x ∈ Uminus h0, v x = -2 * ∫ t, dPhi_dy2 k x (pt t h0) * φ t) (h : ℝ) (hh : h < h0) :
    ∀ x ∈ Uminus h, v x = -2 * ∫ t, dPhi_dy2 k x (pt t h) * v (pt t h) := by
  set w : R2 → ℂ := fun y => v (sig y) with hw
  have hwrep : ∀ y ∈ Uplus (-h0), w y = 2 * ∫ t, dPhi_dy2 k y (pt t (-h0)) * φ t := by
    intro y hy
    have hy' : sig y ∈ Uminus h0 := by
      show (sig y) 1 < h0; simp [sig, pt]; have : -h0 < y 1 := hy; linarith
    simp only [hw]
    rw [hrep _ hy']
    have : ∀ t, dPhi_dy2 k (sig y) (pt t h0) * φ t = -(dPhi_dy2 k y (pt t (-h0)) * φ t) := fun t => by
      rw [K_sig]; ring
    simp_rw [this, integral_neg]; ring
  have hraise := uprc_raise k hk (-h0) φ hφ w hwrep (-h) (by linarith)
  intro x hx
  have hx' : sig x ∈ Uplus (-h) := by
    show -h < (sig x) 1; simp [sig, pt]; have : x 1 < h := hx; linarith
  have e := hraise (sig x) hx'
  simp only [hw, sig_sig] at e
  rw [e]
  have : ∀ t, dPhi_dy2 k (sig x) (pt t (-h)) * v (sig (pt t (-h))) =
      -(dPhi_dy2 k x (pt t h) * v (pt t h)) := fun t => by
    have h1 := dPhi_reflect k x t h
    rw [show pt (x 0) (-(x 1)) = sig x from rfl] at h1
    rw [h1, sig_pt, neg_neg]; ring
  simp_rw [this, integral_neg]; ring

lemma kernel_int_up (k : ℝ) (hk : 0 < k) (x : R2) (h : ℝ) (hx : h < x 1) :
    Integrable (fun t => dPhi_dy2 k x (pt t h)) := by
  have := (Qp1_integrable k hk (x 1 - h) (by linarith) (x 0)).const_mul (-(2 * ((x 1 - h : ℝ) : ℂ)))
  exact this.congr (Eventually.of_forall fun t => by simp only; rw [Kup_eq k hk x t h hx]; ring)

/-- traces of a UPRC representation at a higher line are bounded -/
lemma uprc_trace_bound (k : ℝ) (hk : 0 < k) (h1 : ℝ) (φ : ℝ → ℂ) (hφ : MemLp φ ⊤ volume)
    (u : R2 → ℂ) (hr : ∀ x ∈ Uplus h1, u x = 2 * ∫ t, dPhi_dy2 k x (pt t h1) * φ t) (h : ℝ)
    (hh : h1 + 1 ≤ h) : ∃ M : ℝ, ∀ t, ‖u (pt t h)‖ ≤ M := by
  obtain ⟨Mφ, hM0, hM⟩ := memLp_top_ae_bound hφ
  obtain ⟨B, hB⟩ := kernel_L1_uniform k hk h1 (h - h1)
  refine ⟨2 * (Mφ * B), fun t => ?_⟩
  have hx1 : h1 + 1 ≤ (pt t h : R2) 1 := by simp [pt]; exact hh
  obtain ⟨hint, hle⟩ := hB (pt t h) hx1 (by simp [pt])
  rw [hr (pt t h) (by show h1 < (pt t h : R2) 1; simp [pt]; linarith), norm_mul,
    show ‖(2 : ℂ)‖ = 2 by norm_num]
  gcongr
  calc ‖∫ s, dPhi_dy2 k (pt t h) (pt s h1) * φ s‖ ≤ ∫ s, Mφ * ‖dPhi_dy2 k (pt t h) (pt s h1)‖ := by
        refine norm_integral_le_of_norm_le (hint.norm.const_mul Mφ) ?_
        filter_upwards [hM] with s hs
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right hs (norm_nonneg _)
    _ = Mφ * ∫ s, ‖dPhi_dy2 k (pt t h) (pt s h1)‖ := integral_const_mul _ _
    _ ≤ Mφ * B := by gcongr

lemma cont_line (h : ℝ) : Continuous fun t : ℝ => (pt t h : R2) := by
  have : (fun t : ℝ => (pt t h : R2)) = fun t => t • pt 1 0 + h • pt 0 1 := by
    funext t; ext i; fin_cases i <;> simp [pt]
  rw [this]; fun_prop

set_option maxHeartbeats 1000000 in
/-- the difference of two UPRC solutions satisfies the UPRC -/
theorem uprc_sub (k : ℝ) (hk : 0 < k) (G : Set R2) (u v : R2 → ℂ) (hcu : ContinuousOn u G)
    (hcv : ContinuousOn v G) (hH : IsHelmholtzOn G k (fun x => u x - v x))
    (hu : IsUPRC G k u) (hv : IsUPRC G k v) : IsUPRC G k (fun x => u x - v x) := by
  obtain ⟨-, h1, φ1, hφ1, hs1, hr1⟩ := hu
  obtain ⟨-, h2, φ2, hφ2, hs2, hr2⟩ := hv
  set h := max h1 h2 + 1 with hh
  have hh1 : h1 + 1 ≤ h := by rw [hh]; linarith [le_max_left h1 h2]
  have hh2 : h2 + 1 ≤ h := by rw [hh]; linarith [le_max_right h1 h2]
  have ru := uprc_raise k hk h1 φ1 hφ1 u hr1 h (by linarith)
  have rv := uprc_raise k hk h2 φ2 hφ2 v hr2 h (by linarith)
  obtain ⟨Mu, hMu⟩ := uprc_trace_bound k hk h1 φ1 hφ1 u hr1 h hh1
  obtain ⟨Mv, hMv⟩ := uprc_trace_bound k hk h2 φ2 hφ2 v hr2 h hh2
  have hline : ∀ t, (pt t h : R2) ∈ G := fun t => hs1 (by show h1 < (pt t h : R2) 1; simp [pt]; linarith)
  have hcu' : Continuous fun t => u (pt t h) := hcu.comp_continuous (cont_line h) hline
  have hcv' : Continuous fun t => v (pt t h) := hcv.comp_continuous (cont_line h) hline
  refine ⟨hH, h, fun t => u (pt t h) - v (pt t h), ?_, fun x hx => hs1 (by
    show h1 < x 1; have : h < x 1 := hx; linarith), fun x hx => ?_⟩
  · exact memLp_top_of_bound (hcu'.sub hcv').aestronglyMeasurable (Mu + Mv)
      (Eventually.of_forall fun t => (norm_sub_le _ _).trans (add_le_add (hMu t) (hMv t)))
  · have hx' : h < x 1 := hx
    have hK := kernel_int_up k hk x h hx'
    have i1 : Integrable (fun t => dPhi_dy2 k x (pt t h) * u (pt t h)) :=
      hK.mul_bdd hcu'.aestronglyMeasurable (Eventually.of_forall hMu)
    have i2 : Integrable (fun t => dPhi_dy2 k x (pt t h) * v (pt t h)) :=
      hK.mul_bdd hcv'.aestronglyMeasurable (Eventually.of_forall hMv)
    simp only
    rw [ru x hx, rv x hx, ← mul_sub, ← integral_sub i1 i2]
    congr 1; congr 1; funext t; ring

lemma kernel_int_down (k : ℝ) (hk : 0 < k) (x : R2) (h : ℝ) (hx : x 1 < h) :
    Integrable (fun t => dPhi_dy2 k x (pt t h)) := by
  have hs : -h < (sig x) 1 := by simp [sig, pt]; linarith
  have := (kernel_int_up k hk (sig x) (-h) hs).neg
  refine this.congr (Eventually.of_forall fun t => ?_)
  have h2 := dPhi_reflect k x t h
  rw [show pt (x 0) (-(x 1)) = sig x from rfl] at h2
  rw [Pi.neg_apply, h2, neg_neg]

lemma dprc_trace_bound (k : ℝ) (hk : 0 < k) (h1 : ℝ) (φ : ℝ → ℂ) (hφ : MemLp φ ⊤ volume)
    (u : R2 → ℂ) (hr : ∀ x ∈ Uminus h1, u x = -2 * ∫ t, dPhi_dy2 k x (pt t h1) * φ t) (h : ℝ)
    (hh : h + 1 ≤ h1) : ∃ M : ℝ, ∀ t, ‖u (pt t h)‖ ≤ M := by
  obtain ⟨Mφ, hM0, hM⟩ := memLp_top_ae_bound hφ
  obtain ⟨B, hB⟩ := kernel_L1_uniform k hk (-h1) (h1 - h)
  refine ⟨2 * (Mφ * B), fun t => ?_⟩
  have hx1 : -h1 + 1 ≤ (pt t (-h) : R2) 1 := by simp [pt]; linarith
  obtain ⟨hint, hle⟩ := hB (pt t (-h)) hx1 (by simp [pt])
  have hK : ∀ s, dPhi_dy2 k (pt t h) (pt s h1) = -dPhi_dy2 k (pt t (-h)) (pt s (-h1)) := fun s => by
    have := K_sig k (pt t (-h)) s h1
    rw [sig_pt, neg_neg] at this; exact this
  rw [hr (pt t h) (by show (pt t h : R2) 1 < h1; simp [pt]; linarith), norm_mul,
    show ‖(-2 : ℂ)‖ = 2 by norm_num]
  gcongr
  simp_rw [hK, neg_mul, integral_neg, norm_neg]
  calc ‖∫ s, dPhi_dy2 k (pt t (-h)) (pt s (-h1)) * φ s‖
      ≤ ∫ s, Mφ * ‖dPhi_dy2 k (pt t (-h)) (pt s (-h1))‖ := by
        refine norm_integral_le_of_norm_le (hint.norm.const_mul Mφ) ?_
        filter_upwards [hM] with s hs
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right hs (norm_nonneg _)
    _ = Mφ * ∫ s, ‖dPhi_dy2 k (pt t (-h)) (pt s (-h1))‖ := integral_const_mul _ _
    _ ≤ Mφ * B := by gcongr

set_option maxHeartbeats 1000000 in
theorem dprc_sub (k : ℝ) (hk : 0 < k) (G : Set R2) (u v : R2 → ℂ) (hcu : ContinuousOn u G)
    (hcv : ContinuousOn v G) (hH : IsHelmholtzOn G k (fun x => u x - v x))
    (hu : IsDPRC G k u) (hv : IsDPRC G k v) : IsDPRC G k (fun x => u x - v x) := by
  obtain ⟨-, h1, φ1, hφ1, hs1, hr1⟩ := hu
  obtain ⟨-, h2, φ2, hφ2, hs2, hr2⟩ := hv
  set h := min h1 h2 - 1 with hh
  have hh1 : h + 1 ≤ h1 := by rw [hh]; linarith [min_le_left h1 h2]
  have hh2 : h + 1 ≤ h2 := by rw [hh]; linarith [min_le_right h1 h2]
  have ru := dprc_raise k hk h1 φ1 hφ1 u hr1 h (by linarith)
  have rv := dprc_raise k hk h2 φ2 hφ2 v hr2 h (by linarith)
  obtain ⟨Mu, hMu⟩ := dprc_trace_bound k hk h1 φ1 hφ1 u hr1 h hh1
  obtain ⟨Mv, hMv⟩ := dprc_trace_bound k hk h2 φ2 hφ2 v hr2 h hh2
  have hline : ∀ t, (pt t h : R2) ∈ G := fun t => hs1 (by show (pt t h : R2) 1 < h1; simp [pt]; linarith)
  have hcu' : Continuous fun t => u (pt t h) := hcu.comp_continuous (cont_line h) hline
  have hcv' : Continuous fun t => v (pt t h) := hcv.comp_continuous (cont_line h) hline
  refine ⟨hH, h, fun t => u (pt t h) - v (pt t h), ?_, fun x hx => hs1 (by
    show x 1 < h1; have : x 1 < h := hx; linarith), fun x hx => ?_⟩
  · exact memLp_top_of_bound (hcu'.sub hcv').aestronglyMeasurable (Mu + Mv)
      (Eventually.of_forall fun t => (norm_sub_le _ _).trans (add_le_add (hMu t) (hMv t)))
  · have hx' : x 1 < h := hx
    have hK := kernel_int_down k hk x h hx'
    have i1 : Integrable (fun t => dPhi_dy2 k x (pt t h) * u (pt t h)) :=
      hK.mul_bdd hcu'.aestronglyMeasurable (Eventually.of_forall hMu)
    have i2 : Integrable (fun t => dPhi_dy2 k x (pt t h) * v (pt t h)) :=
      hK.mul_bdd hcv'.aestronglyMeasurable (Eventually.of_forall hMv)
    simp only
    rw [ru x hx, rv x hx, ← mul_sub, ← integral_sub i1 i2]
    congr 1; congr 1; funext t; ring


lemma bc1_sub (S T : Set R2) (hST : S ⊆ T) (S' : Set R2) (hS' : S ⊆ S') (u v : R2 → ℂ)
    (Du Dv : R2 → (R2 →L[ℝ] ℂ)) (hu : IsBC1On T u Du) (hv : IsBC1On S' v Dv) :
    IsBC1On S (fun x => u x - v x) (fun x => Du x - Dv x) := by
  obtain ⟨⟨c1, d1, f1⟩, C1, hC1⟩ := hu
  obtain ⟨⟨c2, d2, f2⟩, C2, hC2⟩ := hv
  refine ⟨⟨(c1.mono hST).sub (c2.mono hS'), (d1.mono hST).sub (d2.mono hS'),
    fun x hx => (f1 x (interior_mono hST hx)).sub (f2 x (interior_mono hS' hx))⟩, C1 + C2, fun x hx => ?_⟩
  obtain ⟨a1, b1⟩ := hC1 x (hST hx)
  obtain ⟨a2, b2⟩ := hC2 x (hS' hx)
  exact ⟨(norm_sub_le _ _).trans (by linarith), (norm_sub_le _ _).trans (by linarith)⟩

lemma helm_sub (G : Set R2) (hG : IsOpen G) (k : ℝ) (u v : R2 → ℂ) (hu : ContDiffOn ℝ 2 u G)
    (hv : ContDiffOn ℝ 2 v G) (hHu : IsHelmholtzOn G k u) (hHv : IsHelmholtzOn G k v) :
    IsHelmholtzOn G k (fun x => u x - v x) := by
  intro y hy
  have c1 := (hu y hy).contDiffAt (hG.mem_nhds hy)
  have c2 := (hv y hy).contDiffAt (hG.mem_nhds hy)
  have hs := c1.laplacian_sub c2
  simp only [Pi.sub_def] at hs
  rw [hs]
  linear_combination hHu y hy - hHv y hy



/-- a TSP-type solution with growth only at infinity -/
def TSPLike (f : ℝ → ℝ) (kp km μ : ℝ) (d1 d2 : ℝ → ℂ) (zp zm : R2 → ℂ) : Prop :=
  ∃ (hp hm : ℝ) (Dzp Dzm : R2 → (R2 →L[ℝ] ℂ)), fsup f < hp ∧ hm < finf f ∧
    ContDiffOn ℝ 2 zp (Dplus f) ∧ ContDiffOn ℝ 2 zm (Dminus f) ∧
    IsBC1On (stripPlus f hp) zp Dzp ∧ IsBC1On (stripMinus f hm) zm Dzm ∧
    IsHelmholtzOn (Dplus f) kp zp ∧ IsHelmholtzOn (Dminus f) km zm ∧
    (∀ s, zp (gpt f s) - zm (gpt f s) = d1 s) ∧
    (∀ s, Dzp (gpt f s) (normal f s) - (μ : ℂ) * Dzm (gpt f s) (normal f s) = d2 s) ∧
    (∃ β C' : ℝ, (∀ x ∈ Dplus f, 1 ≤ |x 1| → |x 1| ^ β * ‖zp x‖ ≤ C') ∧
      ∀ x ∈ Dminus f, 1 ≤ |x 1| → |x 1| ^ β * ‖zm x‖ ≤ C') ∧
    IsUPRC (Dplus f) kp zp ∧ IsDPRC (Dminus f) km zm

lemma tspLike_of_tsp (f : ℝ → ℝ) (kp km μ : ℝ) (d1 d2 : ℝ → ℂ) (zp zm : R2 → ℂ)
    (h : IsTSPSolution f kp km μ d1 d2 zp zm) : TSPLike f kp km μ d1 d2 zp zm := by
  obtain ⟨hp, hm, Dp, Dm, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, ⟨β, C, g1, g2⟩, a11, a12⟩ := h
  exact ⟨hp, hm, Dp, Dm, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10,
    ⟨β, C, fun x hx _ => g1 x hx, fun x hx _ => g2 x hx⟩, a11, a12⟩

set_option maxHeartbeats 1000000 in
lemma tspLike_sub (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp km μ : ℝ) (hpar : ParamCond kp km μ)
    (d1 d2 e1 e2 : ℝ → ℂ) (up um vp vm : R2 → ℂ)
    (hu : TSPLike f kp km μ d1 d2 up um) (hv : TSPLike f kp km μ e1 e2 vp vm) :
    TSPLike f kp km μ (fun s => d1 s - e1 s) (fun s => d2 s - e2 s)
      (fun x => up x - vp x) (fun x => um x - vm x) := by
  obtain ⟨hp1, hm1, Dup, Dum, hhp1, hhm1, cup, cum, bup, bum, Hup, Hum, t1u, t2u,
    ⟨β1, C1, gp1, gm1⟩, Uu, Du'⟩ := hu
  obtain ⟨hp2, hm2, Dvp, Dvm, hhp2, hhm2, cvp, cvm, bvp, bvm, Hvp, Hvm, t1v, t2v,
    ⟨β2, C2, gp2, gm2⟩, Uv, Dv'⟩ := hv
  have fc : Continuous f := hf.1.continuous
  have hc0 : Continuous fun x : R2 => x 0 := (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).continuous
  have hc1 : Continuous fun x : R2 => x 1 := (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).continuous
  have hDp : IsOpen (Dplus f) := isOpen_lt (fc.comp hc0) hc1
  have hDm : IsOpen (Dminus f) := isOpen_lt hc1 (fc.comp hc0)
  set hp := min hp1 hp2
  set hm := max hm1 hm2
  have sP1 : stripPlus f hp ⊆ stripPlus f hp1 := fun x hx =>
    ⟨hx.1, fun h => hx.2 (show hp < x 1 from lt_of_le_of_lt (min_le_left _ _) h)⟩
  have sP2 : stripPlus f hp ⊆ stripPlus f hp2 := fun x hx =>
    ⟨hx.1, fun h => hx.2 (show hp < x 1 from lt_of_le_of_lt (min_le_right _ _) h)⟩
  have sM1 : stripMinus f hm ⊆ stripMinus f hm1 := fun x hx =>
    ⟨hx.1, fun h => hx.2 (show x 1 < hm from lt_of_lt_of_le h (le_max_left _ _))⟩
  have sM2 : stripMinus f hm ⊆ stripMinus f hm2 := fun x hx =>
    ⟨hx.1, fun h => hx.2 (show x 1 < hm from lt_of_lt_of_le h (le_max_right _ _))⟩
  have HP := helm_sub (Dplus f) hDp kp up vp cup cvp Hup Hvp
  have HM := helm_sub (Dminus f) hDm km um vm cum cvm Hum Hvm
  refine ⟨hp, hm, fun x => Dup x - Dvp x, fun x => Dum x - Dvm x, lt_min hhp1 hhp2, max_lt hhm1 hhm2,
    cup.sub cvp, cum.sub cvm, bc1_sub _ _ sP1 _ sP2 _ _ _ _ bup bvp,
    bc1_sub _ _ sM1 _ sM2 _ _ _ _ bum bvm, HP, HM,
    fun s => by simp only; linear_combination t1u s - t1v s,
    fun s => by simp only [ContinuousLinearMap.sub_apply]; linear_combination t2u s - t2v s,
    ⟨min β1 β2, C1 + C2, fun x hx h1 => ?_, fun x hx h1 => ?_⟩,
    uprc_sub kp hpar.1 (Dplus f) up vp cup.continuousOn cvp.continuousOn HP Uu Uv,
    dprc_sub km hpar.2.1 (Dminus f) um vm cum.continuousOn cvm.continuousOn HM Du' Dv'⟩
  · have e1 : |x 1| ^ min β1 β2 ≤ |x 1| ^ β1 := Real.rpow_le_rpow_of_exponent_le h1 (min_le_left _ _)
    have e2 : |x 1| ^ min β1 β2 ≤ |x 1| ^ β2 := Real.rpow_le_rpow_of_exponent_le h1 (min_le_right _ _)
    have a1 := gp1 x hx h1; have a2 := gp2 x hx h1
    calc |x 1| ^ min β1 β2 * ‖up x - vp x‖ ≤ |x 1| ^ min β1 β2 * (‖up x‖ + ‖vp x‖) := by
          gcongr; exact norm_sub_le _ _
      _ ≤ |x 1| ^ β1 * ‖up x‖ + |x 1| ^ β2 * ‖vp x‖ := by rw [mul_add]; gcongr
      _ ≤ C1 + C2 := by linarith
  · have e1 : |x 1| ^ min β1 β2 ≤ |x 1| ^ β1 := Real.rpow_le_rpow_of_exponent_le h1 (min_le_left _ _)
    have e2 : |x 1| ^ min β1 β2 ≤ |x 1| ^ β2 := Real.rpow_le_rpow_of_exponent_le h1 (min_le_right _ _)
    have a1 := gm1 x hx h1; have a2 := gm2 x hx h1
    calc |x 1| ^ min β1 β2 * ‖um x - vm x‖ ≤ |x 1| ^ min β1 β2 * (‖um x‖ + ‖vm x‖) := by
          gcongr; exact norm_sub_le _ _
      _ ≤ |x 1| ^ β1 * ‖um x‖ + |x 1| ^ β2 * ‖vm x‖ := by rw [mul_add]; gcongr
      _ ≤ C1 + C2 := by linarith



/-- the local stability estimate for `TSPLike` solutions -/
lemma local_stab (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp km μ : ℝ) (hpar : ParamCond kp km μ)
    (x0 : R2) (hx0 : x0 ∈ Dplus f) :
    ∃ r > (0 : ℝ), Metric.closedBall x0 r ⊆ Dplus f ∧ ∃ C : ℝ, ∀ (d1 d2 : ℝ → ℂ) (zp zm : R2 → ℂ),
      TSPLike f kp km μ d1 d2 zp zm → IsBC1AlphaGam f (1 / 2) d1 → IsBC0AlphaGam f (1 / 2) d2 →
      ∀ x ∈ Metric.closedBall x0 r,
        ‖zp x‖ ≤ C * (holderNorm1 f (1 / 2) d1 + holderNorm0 f (1 / 2) d2) ∧
        ‖fderiv ℝ zp x‖ ≤ C * (holderNorm1 f (1 / 2) d1 + holderNorm0 f (1 / 2) d2) := by
  obtain ⟨r, hr, hsub, C, hC⟩ := tsp_local_stability_upper f hf kp km μ hpar (1 / 2) (by norm_num)
    (by norm_num) x0 hx0
  refine ⟨r, hr, hsub, C, fun d1 d2 zp zm hz h1 h2 => ?_⟩
  obtain ⟨hp, hm, Dzp, Dzm, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := hz
  exact hC d1 d2 zp zm hp hm Dzp Dzm a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 h1 h2

set_option maxHeartbeats 2000000 in
/-- joint continuity of a family of TSP solutions whose data depend continuously on the
parameter in the Hölder norms -/
theorem joint_cont_generic (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp km μ : ℝ) (hpar : ParamCond kp km μ)
    (W : R2 → (R2 → ℂ) × (R2 → ℂ)) (Dt : R2 → (ℝ → ℂ) × (ℝ → ℂ))
    (hW : ∀ y ∈ Dplus f, TSPLike f kp km μ (Dt y).1 (Dt y).2 (W y).1 (W y).2)
    (hB : ∀ y0 ∈ Dplus f, (∀ y ∈ Dplus f,
        IsBC1AlphaGam f (1 / 2) (fun s => (Dt y).1 s - (Dt y0).1 s) ∧
        IsBC0AlphaGam f (1 / 2) (fun s => (Dt y).2 s - (Dt y0).2 s)) ∧
      Tendsto (fun y => holderNorm1 f (1 / 2) (fun s => (Dt y).1 s - (Dt y0).1 s) +
        holderNorm0 f (1 / 2) (fun s => (Dt y).2 s - (Dt y0).2 s)) (𝓝 y0) (𝓝 0))
    (x0 : R2) (hx0 : x0 ∈ Dplus f) :
    ∃ r > (0 : ℝ),
      ContinuousOn (fun p : R2 × R2 => (W p.2).1 p.1)
        (Metric.closedBall x0 r ×ˢ Metric.closedBall x0 r) ∧
      ContinuousOn (fun p : R2 × R2 => fderiv ℝ (W p.2).1 p.1)
        (Metric.closedBall x0 r ×ˢ Metric.closedBall x0 r) := by
  obtain ⟨r, hr, hsub, C, hC⟩ := local_stab f hf kp km μ hpar x0 hx0
  have fc : Continuous f := hf.1.continuous
  have hc0 : Continuous fun x : R2 => x 0 := (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).continuous
  have hc1 : Continuous fun x : R2 => x 1 := (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).continuous
  have hDp : IsOpen (Dplus f) := isOpen_lt (fc.comp hc0) hc1
  set K := Metric.closedBall x0 r ×ˢ Metric.closedBall x0 r
  -- `C²` of each member
  have hcd : ∀ y ∈ Dplus f, ContDiffOn ℝ 2 (W y).1 (Dplus f) := fun y hy => by
    obtain ⟨_, _, _, _, _, _, a3, _⟩ := hW y hy; exact a3
  -- the differences
  have hdiff : ∀ y1 ∈ Dplus f, ∀ y ∈ Dplus f, ∀ x ∈ Metric.closedBall x0 r,
      ‖(W y).1 x - (W y1).1 x‖ ≤ C * (holderNorm1 f (1 / 2) (fun s => (Dt y).1 s - (Dt y1).1 s) +
        holderNorm0 f (1 / 2) (fun s => (Dt y).2 s - (Dt y1).2 s)) ∧
      ‖fderiv ℝ (W y).1 x - fderiv ℝ (W y1).1 x‖ ≤ C * (holderNorm1 f (1 / 2)
        (fun s => (Dt y).1 s - (Dt y1).1 s) + holderNorm0 f (1 / 2) (fun s => (Dt y).2 s - (Dt y1).2 s)) := by
    intro y1 hy1 y hy x hx
    have hz := tspLike_sub f hf kp km μ hpar _ _ _ _ _ _ _ _ (hW y hy) (hW y1 hy1)
    obtain ⟨hb1, hb2⟩ := (hB y1 hy1).1 y hy
    obtain ⟨e1, e2⟩ := hC _ _ _ _ hz hb1 hb2 x hx
    refine ⟨e1, ?_⟩
    have hxD := hsub hx
    have d1 : DifferentiableAt ℝ (W y).1 x :=
      ((hcd y hy).differentiableOn (by norm_num) x hxD).differentiableAt (hDp.mem_nhds hxD)
    have d2 : DifferentiableAt ℝ (W y1).1 x :=
      ((hcd y1 hy1).differentiableOn (by norm_num) x hxD).differentiableAt (hDp.mem_nhds hxD)
    rw [← fderiv_sub d1 d2]; exact e2
  refine ⟨r, hr, ?_, ?_⟩
  · intro p hp
    obtain ⟨hx1, hy1⟩ := hp
    have hy1D := hsub hy1
    have hx1D := hsub hx1
    rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
    have hN := (hB p.2 hy1D).2
    have t1 : Tendsto (fun q : R2 × R2 => C * (holderNorm1 f (1 / 2) (fun s => (Dt q.2).1 s - (Dt p.2).1 s) +
        holderNorm0 f (1 / 2) (fun s => (Dt q.2).2 s - (Dt p.2).2 s))) (𝓝[K] p) (𝓝 0) := by
      have := (hN.comp (continuous_snd.tendsto p)).const_mul C
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hcont : ContinuousAt (W p.2).1 p.1 :=
      ((hcd p.2 hy1D).continuousOn).continuousAt (hDp.mem_nhds hx1D)
    have t2 : Tendsto (fun q : R2 × R2 => ‖(W p.2).1 q.1 - (W p.2).1 p.1‖) (𝓝[K] p) (𝓝 0) := by
      have := (hcont.tendsto.comp (continuous_fst.tendsto p))
      rw [tendsto_iff_norm_sub_tendsto_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (by have := t1.add t2; rwa [add_zero] at this)
    filter_upwards [self_mem_nhdsWithin] with q hq
    have e := (hdiff p.2 hy1D q.2 (hsub hq.2) q.1 hq.1).1
    calc ‖(W q.2).1 q.1 - (W p.2).1 p.1‖
        ≤ ‖(W q.2).1 q.1 - (W p.2).1 q.1‖ + ‖(W p.2).1 q.1 - (W p.2).1 p.1‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by gcongr
  · intro p hp
    obtain ⟨hx1, hy1⟩ := hp
    have hy1D := hsub hy1
    have hx1D := hsub hx1
    rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
    have hN := (hB p.2 hy1D).2
    have t1 : Tendsto (fun q : R2 × R2 => C * (holderNorm1 f (1 / 2) (fun s => (Dt q.2).1 s - (Dt p.2).1 s) +
        holderNorm0 f (1 / 2) (fun s => (Dt q.2).2 s - (Dt p.2).2 s))) (𝓝[K] p) (𝓝 0) := by
      have := (hN.comp (continuous_snd.tendsto p)).const_mul C
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hcont : ContinuousAt (fderiv ℝ (W p.2).1) p.1 :=
      ((hcd p.2 hy1D).continuousOn_fderiv_of_isOpen hDp (by norm_num)).continuousAt (hDp.mem_nhds hx1D)
    have t2 : Tendsto (fun q : R2 × R2 => ‖fderiv ℝ (W p.2).1 q.1 - fderiv ℝ (W p.2).1 p.1‖) (𝓝[K] p) (𝓝 0) := by
      have := (hcont.tendsto.comp (continuous_fst.tendsto p))
      rw [tendsto_iff_norm_sub_tendsto_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (by have := t1.add t2; rwa [add_zero] at this)
    filter_upwards [self_mem_nhdsWithin] with q hq
    have e := (hdiff p.2 hy1D q.2 (hsub hq.2) q.1 hq.1).2
    calc ‖fderiv ℝ (W q.2).1 q.1 - fderiv ℝ (W p.2).1 p.1‖
        ≤ ‖fderiv ℝ (W q.2).1 q.1 - fderiv ℝ (W p.2).1 q.1‖ +
          ‖fderiv ℝ (W p.2).1 q.1 - fderiv ℝ (W p.2).1 p.1‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by gcongr


lemma bc1_smul (S : Set R2) (c : ℂ) (u : R2 → ℂ) (Du : R2 → (R2 →L[ℝ] ℂ)) (hu : IsBC1On S u Du) :
    IsBC1On S (fun x => c * u x) (fun x => c • Du x) := by
  obtain ⟨⟨c1, d1, f1⟩, C1, hC1⟩ := hu
  refine ⟨⟨continuousOn_const.mul c1, d1.const_smul c, fun x hx => ?_⟩, ‖c‖ * C1, fun x hx => ?_⟩
  · exact (f1 x hx).const_smul c
  · obtain ⟨a, b⟩ := hC1 x hx
    exact ⟨by rw [norm_mul]; gcongr, by rw [norm_smul]; gcongr⟩

lemma helm_smul (G : Set R2) (hG : IsOpen G) (k : ℝ) (c : ℂ) (u : R2 → ℂ) (hu : ContDiffOn ℝ 2 u G)
    (hH : IsHelmholtzOn G k u) : IsHelmholtzOn G k (fun x => c * u x) := by
  intro y hy
  have c1 := (hu y hy).contDiffAt (hG.mem_nhds hy)
  have hs := InnerProductSpace.laplacian_smul c c1
  have e : (fun x => c * u x) = c • u := by funext x; simp [smul_eq_mul]
  rw [e, hs]
  simp only [smul_eq_mul, Pi.smul_apply]
  linear_combination c * hH y hy

lemma uprc_smul (G : Set R2) (hG : IsOpen G) (k : ℝ) (c : ℂ) (u : R2 → ℂ) (hcu : ContDiffOn ℝ 2 u G)
    (hu : IsUPRC G k u) : IsUPRC G k (fun x => c * u x) := by
  obtain ⟨hH, h, φ, hφ, hs, hr⟩ := hu
  refine ⟨helm_smul G hG k c u hcu hH, h, fun t => c * φ t, hφ.const_mul c, hs, fun x hx => ?_⟩
  simp only
  rw [hr x hx]
  rw [show c * (2 * ∫ t, dPhi_dy2 k x (pt t h) * φ t) = 2 * (c * ∫ t, dPhi_dy2 k x (pt t h) * φ t) by ring,
    ← integral_const_mul]
  congr 1; congr 1; funext t; ring

lemma dprc_smul (G : Set R2) (hG : IsOpen G) (k : ℝ) (c : ℂ) (u : R2 → ℂ) (hcu : ContDiffOn ℝ 2 u G)
    (hu : IsDPRC G k u) : IsDPRC G k (fun x => c * u x) := by
  obtain ⟨hH, h, φ, hφ, hs, hr⟩ := hu
  refine ⟨helm_smul G hG k c u hcu hH, h, fun t => c * φ t, hφ.const_mul c, hs, fun x hx => ?_⟩
  simp only
  rw [hr x hx]
  rw [show c * (-2 * ∫ t, dPhi_dy2 k x (pt t h) * φ t) = -2 * (c * ∫ t, dPhi_dy2 k x (pt t h) * φ t) by ring,
    ← integral_const_mul]
  congr 1; congr 1; funext t; ring

lemma tspLike_smul (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp km μ : ℝ) (c : ℂ) (d1 d2 : ℝ → ℂ)
    (zp zm : R2 → ℂ) (hz : TSPLike f kp km μ d1 d2 zp zm) :
    TSPLike f kp km μ (fun s => c * d1 s) (fun s => c * d2 s) (fun x => c * zp x) (fun x => c * zm x) := by
  obtain ⟨hp, hm, Dzp, Dzm, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, ⟨β, C, gp, gm⟩, a12, a13⟩ := hz
  have fc : Continuous f := hf.1.continuous
  have hc0 : Continuous fun x : R2 => x 0 := (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).continuous
  have hc1 : Continuous fun x : R2 => x 1 := (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).continuous
  have hDp : IsOpen (Dplus f) := isOpen_lt (fc.comp hc0) hc1
  have hDm : IsOpen (Dminus f) := isOpen_lt hc1 (fc.comp hc0)
  refine ⟨hp, hm, fun x => c • Dzp x, fun x => c • Dzm x, a1, a2, contDiffOn_const.mul a3,
    contDiffOn_const.mul a4, bc1_smul _ c _ _ a5, bc1_smul _ c _ _ a6,
    helm_smul _ hDp kp c zp a3 a7, helm_smul _ hDm km c zm a4 a8,
    fun s => by simp only; rw [← a9 s]; ring,
    fun s => by simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]; rw [← a10 s]; ring,
    ⟨β, ‖c‖ * C, fun x hx h1 => ?_, fun x hx h1 => ?_⟩,
    uprc_smul _ hDp kp c zp a3 a12, dprc_smul _ hDm km c zm a4 a13⟩
  · rw [norm_mul, show |x 1| ^ β * (‖c‖ * ‖zp x‖) = ‖c‖ * (|x 1| ^ β * ‖zp x‖) by ring]
    gcongr; exact gp x hx h1
  · rw [norm_mul, show |x 1| ^ β * (‖c‖ * ‖zm x‖) = ‖c‖ * (|x 1| ^ β * ‖zm x‖) by ring]
    gcongr; exact gm x hx h1

set_option maxHeartbeats 2000000 in
theorem solution (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp km μ : ℝ)
    (hpar : ParamCond kp km μ) (U : R2 → (R2 → ℂ) × (R2 → ℂ))
    (hU : ∀ y ∈ Dplus f, IsTSPSolution f kp km μ (incData f (pointSource kp y)).1
      (incData f (pointSource kp y)).2 (U y).1 (U y).2)
    (z : R2) (hz : z ∈ Dplus f) (ν : R2) (u : (R2 → ℂ) × (R2 → ℂ))
    (hu : IsTSPSolution f kp km μ (incData f (dipoleSource kp z ν)).1
      (incData f (dipoleSource kp z ν)).2 u.1 u.2) :
    ∀ x ∈ Dplus f, HasDerivAt (fun t : ℝ => (U (z - t • ν)).1 x) (u.1 x) 0 := by
  intro x hx
  obtain ⟨r, hr, hsub, C, hC⟩ := local_stab f hf kp km μ hpar x hx
  obtain ⟨hmem, hT⟩ := incData_point_diffquot f hf kp hpar.1 ν (1 / 2) (by norm_num) (by norm_num) z hz
  have fc : Continuous f := hf.1.continuous
  have hc0 : Continuous fun x : R2 => x 0 := (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).continuous
  have hc1 : Continuous fun x : R2 => x 1 := (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).continuous
  have hDp : IsOpen (Dplus f) := isOpen_lt (fc.comp hc0) hc1
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), z - t • ν ∈ Dplus f ∧ t ≠ 0 := by
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), z - t • ν ∈ Dplus f := by
      have hc : Continuous fun t : ℝ => z - t • ν := continuous_const.sub (continuous_id.smul continuous_const)
      have := hc.continuousAt (x := 0) |>.preimage_mem_nhds (hDp.mem_nhds (by simpa using hz))
      exact this
    filter_upwards [h1.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht0
    exact ⟨ht, ht0⟩
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_norm_sub_tendsto_zero]
  have hB := hT.const_mul C
  rw [mul_zero] at hB
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hB
  filter_upwards [hev] with t ht
  obtain ⟨htD, ht0⟩ := ht
  have h1 := tspLike_sub f hf kp km μ hpar _ _ _ _ _ _ _ _
    (tspLike_of_tsp _ _ _ _ _ _ _ _ (hU _ htD)) (tspLike_of_tsp _ _ _ _ _ _ _ _ (hU z hz))
  have h2 := tspLike_smul f hf kp km μ ((t : ℂ)⁻¹) _ _ _ _ h1
  have h3 := tspLike_sub f hf kp km μ hpar _ _ _ _ _ _ _ _ h2 (tspLike_of_tsp _ _ _ _ _ _ _ _ hu)
  obtain ⟨hb1, hb2⟩ := hmem t ht0 htD
  have e := (hC _ _ _ _ h3 hb1 hb2 x (Metric.mem_closedBall_self hr.le)).1
  simp only [zero_add, zero_smul, sub_zero] at e ⊢
  rw [Complex.real_smul, Complex.ofReal_inv]
  exact e
