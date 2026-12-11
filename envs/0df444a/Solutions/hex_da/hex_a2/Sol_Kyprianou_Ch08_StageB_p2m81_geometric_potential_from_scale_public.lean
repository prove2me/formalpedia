-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.p2m81_geometric_potential_from_scale_public
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T13:32:29.688061+00:00
-- url     : https://prove2.me/submissions/ca7b8640-ceae-4db9-a6c8-831b59521427

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

private noncomputable def lapKernel (s y : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-s * y))

private theorem measurable_lapKernel (s : ℝ) : Measurable (lapKernel s) := by
  unfold lapKernel
  fun_prop

private noncomputable def lap (s : ℝ) (μ : Measure ℝ) : ℝ≥0∞ := ∫⁻ y, lapKernel s y ∂μ

private theorem ae_nonneg_of_Iio_null {μ : Measure ℝ} (h : μ (Iio 0) = 0) :
    ∀ᵐ y ∂μ, 0 ≤ y := by
  rw [ae_iff]
  simp_rw [not_le]
  exact h

private theorem lap_le_one (s : ℝ) (hs : 0 < s) (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hρ : ρ (Iio 0) = 0) : lap s ρ ≤ 1 := by
  calc
    lap s ρ ≤ ∫⁻ _ : ℝ, (1 : ℝ≥0∞) ∂ρ := by
      apply lintegral_mono_ae
      filter_upwards [ae_nonneg_of_Iio_null hρ] with y hy
      unfold lapKernel
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (by nlinarith))
    _ = 1 := by simp

private theorem lap_pos (s : ℝ) (ρ : Measure ℝ) [IsProbabilityMeasure ρ] : 0 < lap s ρ := by
  rw [lap, lintegral_pos_iff_support (measurable_lapKernel s)]
  simp [Function.support, lapKernel, Real.exp_pos]

private theorem lap_interval (s : ℝ) (hs : 0 < s) (y : ℝ) (hy : 0 ≤ y) :
    (∫⁻ x in Ioo 0 y, lapKernel s x) =
      ENNReal.ofReal (1 / s) * (1 - lapKernel s y) := by
  have hc : Continuous (fun x : ℝ ↦ Real.exp (-s * x)) := by fun_prop
  have hi : IntegrableOn (fun x : ℝ ↦ Real.exp (-s * x)) (Ioc 0 y) :=
    (hc.intervalIntegrable 0 y).1
  rw [restrict_Ioo_eq_restrict_Ioc]
  unfold lapKernel
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun x ↦ (Real.exp_pos _).le)),
    ← intervalIntegral.integral_of_le hy]
  rw [intervalIntegral.integral_comp_mul_left Real.exp (neg_ne_zero.mpr hs.ne'), integral_exp,
    mul_zero, Real.exp_zero, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  change (-s)⁻¹ * (Real.exp (-s * y) - 1) = 1 / s * (1 - Real.exp (-s * y))
  rw [inv_neg, one_div]
  ring

private noncomputable def tail (d : ℝ) (ρ : Measure ℝ) : Measure ℝ :=
  ENNReal.ofReal d • (volume.restrict (Ioi 0)).withDensity (fun x ↦ ρ (Ioi x))

private theorem tail_density_measurable (ρ : Measure ℝ) : Measurable (fun x : ℝ ↦ ρ (Ioi x)) :=
  (show Antitone (fun x : ℝ ↦ ρ (Ioi x)) from fun _ _ h ↦ measure_mono (Ioi_subset_Ioi h)).measurable

private theorem tail_null (d : ℝ) (ρ : Measure ℝ) {A : Set ℝ}
    (hA : (volume.restrict (Ioi (0 : ℝ))) A = 0) : tail d ρ A = 0 := by
  rw [tail, Measure.smul_apply, withDensity_absolutelyContinuous _ _ hA, smul_zero]

/-- Tonelli reduces the tail transform to integrating the kernel over `0 < x < y`. -/
private theorem lap_tail (s d : ℝ) (hs : 0 < s) (hd : 0 < d) (ρ : Measure ℝ)
    [IsProbabilityMeasure ρ] (hρ : ρ (Iio 0) = 0) :
    lap s (tail d ρ) = ENNReal.ofReal (d / s) * (1 - lap s ρ) := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let g := fun x y : ℝ ↦ (Ioi x).indicator (fun _ ↦ lapKernel s x) y
  have hg : Measurable (Function.uncurry g) := by
    have hm : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
      measurableSet_lt measurable_fst measurable_snd
    exact ((measurable_lapKernel s).comp measurable_fst).indicator hm
  unfold lap tail
  rw [lintegral_smul_measure,
    lintegral_withDensity_eq_lintegral_mul _ (tail_density_measurable ρ) (measurable_lapKernel s)]
  change ENNReal.ofReal d * (∫⁻ x, ρ (Ioi x) * lapKernel s x ∂μ) = _
  have hinner (x : ℝ) : (∫⁻ y, g x y ∂ρ) = ρ (Ioi x) * lapKernel s x := by
    simp [g, lintegral_indicator measurableSet_Ioi, mul_comm]
  simp_rw [← hinner]
  rw [lintegral_lintegral_swap (μ := μ) (ν := ρ) hg.aemeasurable]
  have houter (y : ℝ) : (∫⁻ x, g x y ∂μ) = ∫⁻ x in Ioo 0 y, lapKernel s x := by
    have he : (fun x ↦ g x y) = (Iio y).indicator (lapKernel s) := by
      funext x
      rfl
    rw [he, lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
    rw [inter_comm]
    rfl
  simp_rw [houter]
  rw [lintegral_congr_ae (show (fun y ↦ ∫⁻ x in Ioo 0 y, lapKernel s x) =ᵐ[ρ]
      (fun y ↦ ENNReal.ofReal (1 / s) * (1 - lapKernel s y)) from by
        filter_upwards [ae_nonneg_of_Iio_null hρ] with y hy
        exact lap_interval s hs y hy)]
  have hsub : (∫⁻ y, (1 : ℝ≥0∞) - lapKernel s y ∂ρ) = 1 - ∫⁻ y, lapKernel s y ∂ρ := by
    rw [lintegral_sub' (measurable_lapKernel s).aemeasurable
      ((lap_le_one s hs ρ hρ).trans_lt ENNReal.one_lt_top).ne]
    · simp
    · filter_upwards [ae_nonneg_of_Iio_null hρ] with y hy
      unfold lapKernel
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (by nlinarith))
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hsub, ← mul_assoc,
    ← ENNReal.ofReal_mul hd.le, mul_one_div]

private theorem lap_conv (s : ℝ) (μ κ : Measure ℝ) [SFinite κ] :
    lap s (μ ∗ κ) = lap s μ * lap s κ := by
  rw [lap, Measure.lintegral_conv (measurable_lapKernel s)]
  have hm (x y : ℝ) : lapKernel s (x + y) = lapKernel s x * lapKernel s y := by
    unfold lapKernel
    rw [mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  simp_rw [hm]
  rw [lintegral_lintegral_mul (measurable_lapKernel s).aemeasurable
    (measurable_lapKernel s).aemeasurable]
  rfl

private theorem conv_apply_set (μ κ : Measure ℝ) [SFinite κ] {A : Set ℝ}
    (hA : MeasurableSet A) : (μ ∗ κ) A = ∫⁻ x, κ {y | x + y ∈ A} ∂μ := by
  rw [Measure.conv, Measure.map_apply (by fun_prop) hA,
    Measure.prod_apply (hA.preimage (by fun_prop))]
  rfl

private theorem conv_Iio_null (μ κ : Measure ℝ) [SFinite κ]
    (hμ : μ (Iio 0) = 0) (hκ : κ (Iio 0) = 0) : (μ ∗ κ) (Iio 0) = 0 := by
  rw [conv_apply_set μ κ measurableSet_Iio]
  calc
    _ = ∫⁻ _ : ℝ, (0 : ℝ≥0∞) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [ae_nonneg_of_Iio_null hμ] with x hx
      refine measure_mono_null ?_ hκ
      intro y hy
      change x + y < 0 at hy
      change y < 0
      linarith
    _ = 0 := lintegral_zero

private theorem conv_singleton_null (μ κ : Measure ℝ) [SFinite κ]
    (hκ : ∀ y : ℝ, κ {y} = 0) (a : ℝ) : (μ ∗ κ) {a} = 0 := by
  rw [conv_apply_set μ κ (measurableSet_singleton a)]
  have he (x : ℝ) : {y : ℝ | x + y ∈ ({a} : Set ℝ)} = {a - x} := by
    ext y
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor <;> intro h <;> linarith
  simp_rw [he, hκ, lintegral_zero]

private noncomputable def renewal (ρ κ : Measure ℝ) : ℕ → Measure ℝ
  | 0 => ρ
  | n + 1 => renewal ρ κ n ∗ κ

private theorem lap_renewal (s : ℝ) (ρ κ : Measure ℝ) [SFinite κ] (n : ℕ) :
    lap s (renewal ρ κ n) = lap s ρ * lap s κ ^ n := by
  induction n with
  | zero => simp [renewal]
  | succ n ih => rw [renewal, lap_conv, ih, pow_succ, mul_assoc]

private theorem lower_interval_finite {ν : Measure ℝ} (hν : lap 1 ν < ⊤) (x : ℝ) :
    ν (Iic x) < ⊤ := by
  have hb : lapKernel 1 x * ν (Iic x) ≤ lap 1 ν := by
    rw [← setLIntegral_const]
    refine (setLIntegral_mono' measurableSet_Iic (fun y hy ↦ ?_)).trans
      (lintegral_mono' Measure.restrict_le_self le_rfl)
    unfold lapKernel
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    change y ≤ x at hy
    linarith
  by_contra! h
  rw [top_unique h, ENNReal.mul_top (by simp [lapKernel, Real.exp_pos])] at hb
  exact (not_le_of_gt hν) hb

theorem solution (f : ℝ → ℝ) (hpos : ∀ s : ℝ, 0 < s → 0 < f s)
    (d : ℝ) (hd : 0 < d) (ρ : Measure ℝ)
    (hprob : IsProbabilityMeasure ρ)
    (hsupp : ρ (Iio (0 : ℝ)) = 0)
    (hdraw : ∀ s : ℝ, 0 < s →
      (f d - f s) * (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-s * y)) ∂ρ).toReal =
        f d * (1 - s / d)) :
    ∃ ν : Measure ℝ,
      ν (Iio (0 : ℝ)) = 0 ∧
      (∀ x : ℝ, 0 ≤ x → ν (Iic x) < ⊤) ∧
      (∀ s : ℝ, 0 < s →
        (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-s * y)) ∂ν) =
          ENNReal.ofReal (s / f s)) ∧
      (∀ x : ℝ, 0 < x →
        ν {x} = ENNReal.ofReal (d / f d) * ρ {x}) := by
  let := hprob
  let κ := tail d ρ
  have hκfin : SFinite κ := by
    dsimp [κ, tail]
    infer_instance
  -- Start with the drawdown law and add one copy of the tail kernel at each step.
  let terms := renewal ρ κ
  let c := ENNReal.ofReal (d / f d)
  let ν := c • Measure.sum terms
  have hκsupp : κ (Iio 0) = 0 := by
    apply tail_null
    rw [Measure.restrict_apply measurableSet_Iio]
    have hempty : Iio (0 : ℝ) ∩ Ioi 0 = ∅ := by
      ext y
      simp only [mem_inter_iff, mem_Iio, mem_Ioi, mem_empty_iff_false]
      exact ⟨fun hy ↦ (not_lt_of_gt hy.2) hy.1, False.elim⟩
    rw [hempty, measure_empty]
  have hκatom (x : ℝ) : κ {x} = 0 := tail_null d ρ (by simp)
  have htransform (s : ℝ) (hs : 0 < s) : lap s ν = ENNReal.ofReal (s / f s) := by
    let L := (lap s ρ).toReal
    have hLtop : lap s ρ ≠ ⊤ := ((lap_le_one s hs ρ hsupp).trans_lt ENNReal.one_lt_top).ne
    have hL : 0 < L := ENNReal.toReal_pos (lap_pos s ρ).ne' hLtop
    have hLle : L ≤ 1 := by simpa [L] using ENNReal.toReal_mono ENNReal.one_ne_top (lap_le_one s hs ρ hsupp)
    have hLcast : ENNReal.ofReal L = lap s ρ := ENNReal.ofReal_toReal hLtop
    let k := d / s * (1 - L)
    let r := d / s * L * f s / f d
    have hfd := hpos d hd
    have hfs := hpos s hs
    have hk : 0 ≤ k := mul_nonneg (by positivity) (sub_nonneg.mpr hLle)
    have hr : 0 < r := by dsimp [r]; positivity
    have hkr : 1 - k = r := by
      have hh := hdraw s hs
      change (f d - f s) * L = f d * (1 - s / d) at hh
      dsimp [k, r]
      field_simp at hh ⊢
      nlinarith
    have hkLap : lap s κ = ENNReal.ofReal k := by
      rw [show κ = tail d ρ from rfl, lap_tail s d hs hd ρ hsupp, ← hLcast,
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hL.le,
        ← ENNReal.ofReal_mul (by positivity)]
    have hrest : 1 - lap s κ = ENNReal.ofReal r := by
      rw [hkLap, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hk, hkr]
    calc
      lap s ν = c * ∑' n, lap s (terms n) := by
        simp only [ν, lap, lintegral_smul_measure, smul_eq_mul, lintegral_sum_measure]
      _ = c * (lap s ρ * (1 - lap s κ)⁻¹) := by
        simp_rw [show ∀ n, lap s (terms n) = lap s ρ * lap s κ ^ n from lap_renewal s ρ κ,
          ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
      _ = ENNReal.ofReal (s / f s) := by
        rw [hrest, ← hLcast, ← ENNReal.ofReal_inv_of_pos hr,
          ← ENNReal.ofReal_mul hL.le, show c = ENNReal.ofReal (d / f d) from rfl,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        dsimp [r]
        field_simp
  refine ⟨ν, ?_, fun x _ ↦ lower_interval_finite (htransform 1 zero_lt_one ▸ ENNReal.ofReal_lt_top) x,
    htransform, ?_⟩
  · have hn (n : ℕ) : terms n (Iio 0) = 0 := by
      induction n with
      | zero => exact hsupp
      | succ n ih => exact conv_Iio_null _ _ ih hκsupp
    simp [ν, Measure.sum_apply _ measurableSet_Iio, hn]
  · intro x _
    have hn (n : ℕ) : terms (n + 1) {x} = 0 := conv_singleton_null _ _ hκatom x
    rw [show ν = c • Measure.sum terms from rfl, Measure.smul_apply,
      Measure.sum_apply _ (measurableSet_singleton x)]
    have hz : (∑' n, terms n {x}) = terms 0 {x} := by
      apply tsum_eq_single 0
      intro n h
      cases n with
      | zero => exact (h rfl).elim
      | succ n => exact hn n
    rw [hz]
    rfl
