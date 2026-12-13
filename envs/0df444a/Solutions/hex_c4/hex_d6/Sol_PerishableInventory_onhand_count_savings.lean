-- Prove2me | solution 1 for PerishableInventory.onhand_count_savings
-- status  : ACCEPTED   (prove)
-- author  : @Ming Hu
-- created : 2026-12-13T21:51:42.723607+00:00
-- url     : https://prove2.me/submissions/9e0200b4-a68f-4eea-a1ba-72c5dcabbe49

import Mathlib
import Definitions.hex_66.hex_49.Def_perishable_inventory_onhand
import Theorems.hex_db.hex_41.Thm_PerishableInventory_base_stock_average_cost
import Theorems.hex_86.hex_36.Thm_PerishableInventory_expiry_rate_shape
import Theorems.hex_eb.hex_25.Thm_PerishableInventory_packing_recursion
import Theorems.hex_1c.hex_b0.Thm_PerishableInventory_newsvendor_lower_bound
import Theorems.hex_90.hex_b0.Thm_PerishableInventory_onhand_rule_savings

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
open PerishableInventory

set_option linter.unusedSectionVars false

/-! ## A. Facts about the demand law under the density bound -/

lemma p5y_D_meas {μ : Measure ℝ} (S : DemandEnv μ) (t : ℕ) : Measurable (S.D t) :=
  (S.meas t).mono (S.𝓕.le (t + 1)) le_rfl

lemma p5y_demand_nonneg {μ : Measure ℝ} (hμ : μ (Set.Iio 0) = 0) (S : DemandEnv μ) :
    ∀ᵐ ω ∂S.P, ∀ t, 0 ≤ S.D t ω := by
  rw [ae_all_iff]
  intro t
  have h1 : S.P (S.D t ⁻¹' Set.Iio 0) = 0 := by
    have := Measure.map_apply (μ := S.P) (p5y_D_meas S t) (measurableSet_Iio (a := (0 : ℝ)))
    rw [S.law t, hμ] at this
    exact this.symm
  rw [ae_iff]
  have hset : {ω | ¬ 0 ≤ S.D t ω} = S.D t ⁻¹' Set.Iio 0 := by
    ext ω; simp
  rw [hset]; exact h1

lemma p5y_F_sub (μ : Measure ℝ) [IsProbabilityMeasure μ] (a b : ℝ) (hab : a ≤ b) :
    (μ (Set.Iic b)).toReal - (μ (Set.Iic a)).toReal = (μ (Set.Ioc a b)).toReal := by
  rw [← Set.Iic_union_Ioc_eq_Iic hab, measure_union (Set.Iic_disjoint_Ioc le_rfl)
    measurableSet_Ioc, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  ring

lemma p5y_F_mono (μ : Measure ℝ) [IsProbabilityMeasure μ] (a b : ℝ) (hab : a ≤ b) :
    (μ (Set.Iic a)).toReal ≤ (μ (Set.Iic b)).toReal :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.Iic_subset_Iic.2 hab))

lemma p5y_F_lip (μ : Measure ℝ) [IsProbabilityMeasure μ] (M : ℝ)
    (hM : ∀ a b : ℝ, a ≤ b → (μ (Set.Ioc a b)).toReal ≤ M * (b - a)) (a b : ℝ) (hab : a ≤ b) :
    (μ (Set.Iic b)).toReal ≤ (μ (Set.Iic a)).toReal + M * (b - a) := by
  have := p5y_F_sub μ a b hab
  have := hM a b hab
  linarith

lemma p5y_M_pos (μ : Measure ℝ) [IsProbabilityMeasure μ] (M : ℝ)
    (hM : ∀ a b : ℝ, a ≤ b → (μ (Set.Ioc a b)).toReal ≤ M * (b - a)) : 0 < M := by
  by_contra hcon
  push Not at hcon
  have h0 : ∀ n : ℕ, μ (Set.Ioc (-(n : ℝ)) n) = 0 := by
    intro n
    have h1 := hM (-(n : ℝ)) n (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
    have h2 : M * ((n : ℝ) - -(n : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hcon (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
    have h3 : (μ (Set.Ioc (-(n : ℝ)) n)).toReal = 0 :=
      le_antisymm (h1.trans h2) ENNReal.toReal_nonneg
    rcases (ENNReal.toReal_eq_zero_iff _).1 h3 with h | h
    · exact h
    · exact absurd h (measure_ne_top _ _)
  have hU : (Set.univ : Set ℝ) = ⋃ n : ℕ, Set.Ioc (-(n : ℝ)) n := by
    ext y
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_Ioc, true_iff]
    obtain ⟨n, hn⟩ := exists_nat_gt |y|
    exact ⟨n, by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩
  have : μ Set.univ = 0 := by rw [hU]; exact measure_iUnion_null h0
  simp at this

lemma p5y_F_cont (μ : Measure ℝ) [IsProbabilityMeasure μ] (M : ℝ)
    (hM : ∀ a b : ℝ, a ≤ b → (μ (Set.Ioc a b)).toReal ≤ M * (b - a)) :
    Continuous (fun y => (μ (Set.Iic y)).toReal) := by
  have hM0 := (p5y_M_pos μ M hM).le
  refine (LipschitzWith.of_dist_le' (K := M) (fun a b => ?_)).continuous
  rw [Real.dist_eq, Real.dist_eq]
  rcases le_total a b with hab | hab
  · have h1 := p5y_F_lip μ M hM a b hab
    have h2 := p5y_F_mono μ a b hab
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · have h1 := p5y_F_lip μ M hM b a hab
    have h2 := p5y_F_mono μ b a hab
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith

lemma p5y_F_neg (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0) (y : ℝ)
    (hy : y < 0) : (μ (Set.Iic y)).toReal = 0 := by
  have : μ (Set.Iic y) = 0 := measure_mono_null (Set.Iic_subset_Iio.2 hy) hμ
  rw [this]; rfl

lemma p5y_z_nonneg (μ : Measure ℝ) (h p : ℝ) : 0 ≤ nvTarget μ h p := by
  unfold nvTarget
  exact Real.sInf_nonneg (fun y hy => hy.1)

lemma p5y_F_lt (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0) (h p : ℝ)
    (hh : 0 < h) (hp : 0 < p) (y : ℝ) (hy : y < nvTarget μ h p) :
    (μ (Set.Iic y)).toReal < p / (p + h) := by
  rcases lt_or_ge y 0 with hy0 | hy0
  · rw [p5y_F_neg μ hμ y hy0]; positivity
  · by_contra hcon
    push Not at hcon
    have hmem : y ∈ {y : ℝ | 0 ≤ y ∧ p / (p + h) ≤ (μ (Set.Iic y)).toReal} := ⟨hy0, hcon⟩
    have : nvTarget μ h p ≤ y := csInf_le ⟨0, fun a ha => ha.1⟩ hmem
    linarith

lemma p5y_cdf_ge (μ : Measure ℝ) [IsProbabilityMeasure μ] (h p : ℝ) (hh : 0 < h)
    (hp : 0 < p) : p / (p + h) ≤ (μ (Set.Iic (nvTarget μ h p))).toReal := by
  have hρ1 : p / (p + h) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hcdf : ∀ y, (μ (Set.Iic y)).toReal = cdf μ y := fun y => by
    rw [cdf_eq_real, measureReal_def]
  have hne : {y : ℝ | 0 ≤ y ∧ p / (p + h) ≤ (μ (Set.Iic y)).toReal}.Nonempty := by
    obtain ⟨y, hy1, hy2⟩ :=
      (((tendsto_cdf_atTop μ).eventually (lt_mem_nhds hρ1)).and (eventually_ge_atTop 0)).exists
    exact ⟨y, hy2, by rw [hcdf]; exact hy1.le⟩
  unfold nvTarget
  set z := sInf {y : ℝ | 0 ≤ y ∧ p / (p + h) ≤ (μ (Set.Iic y)).toReal}
  have hrc : Tendsto (cdf μ) (𝓝[>] z) (𝓝 (cdf μ z)) :=
    ((cdf μ).right_continuous z).tendsto.mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
  have hev : ∀ᶠ y in 𝓝[>] z, p / (p + h) ≤ cdf μ y := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    obtain ⟨a, ha, hay⟩ := exists_lt_of_csInf_lt hne hy
    rw [← hcdf]
    exact ha.2.trans (ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (Set.Iic_subset_Iic.2 hay.le)))
  rw [hcdf]
  exact ge_of_tendsto hrc hev

lemma p5y_F_z (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0) (M : ℝ)
    (hM : ∀ a b : ℝ, a ≤ b → (μ (Set.Ioc a b)).toReal ≤ M * (b - a)) (h p : ℝ)
    (hh : 0 < h) (hp : 0 < p) :
    (μ (Set.Iic (nvTarget μ h p))).toReal = p / (p + h) := by
  refine le_antisymm ?_ (p5y_cdf_ge μ h p hh hp)
  refine le_of_forall_pos_lt_add (fun ε hε => ?_)
  have hM0 := p5y_M_pos μ M hM
  set z := nvTarget μ h p
  have hδ : 0 < ε / (M + 1) := by positivity
  have h1 := p5y_F_lip μ M hM (z - ε / (M + 1)) z (by linarith)
  have h2 := p5y_F_lt μ hμ h p hh hp (z - ε / (M + 1)) (by linarith)
  have h3 : M * (z - (z - ε / (M + 1))) < ε := by
    rw [sub_sub_cancel, mul_div_assoc', div_lt_iff₀ (by linarith)]
    nlinarith
  linarith

lemma p5y_z_pos (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0) (M : ℝ)
    (hM : ∀ a b : ℝ, a ≤ b → (μ (Set.Ioc a b)).toReal ≤ M * (b - a)) (h p : ℝ)
    (hh : 0 < h) (hp : 0 < p) : 0 < nvTarget μ h p := by
  rcases (p5y_z_nonneg μ h p).lt_or_eq with hz | hz
  · exact hz
  · exfalso
    have hF := p5y_F_z μ hμ M hM h p hh hp
    rw [← hz] at hF
    have hM0 := p5y_M_pos μ M hM
    have h0 : (μ (Set.Iic (0 : ℝ))).toReal ≤ 0 := by
      refine le_of_forall_pos_le_add (fun ε hε => ?_)
      have hδ : 0 < ε / (M + 1) := by positivity
      have h1 := p5y_F_lip μ M hM (-(ε / (M + 1))) 0 (by linarith)
      rw [p5y_F_neg μ hμ (-(ε / (M + 1))) (by linarith)] at h1
      have h3 : M * (0 - -(ε / (M + 1))) ≤ ε := by
        rw [zero_sub, neg_neg, mul_div_assoc', div_le_iff₀ (by linarith)]
        nlinarith
      linarith
    have : 0 < p / (p + h) := by positivity
    linarith

/-! ## The one-period cost `g` (copied from verified proofs) -/

lemma p5y_int_mis (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ)
    (h p s : ℝ) :
    Integrable (fun x : ℝ => h * max 0 (s - x) + p * max 0 (x - s)) μ := by
  have h1 : Integrable (fun x : ℝ => max 0 (s - x)) μ := by
    have := ((integrable_const s).sub hint).pos_part
    refine this.congr (Eventually.of_forall fun y => ?_)
    simp [max_comm]
  have h2 : Integrable (fun x : ℝ => max 0 (x - s)) μ := by
    have := (hint.sub (integrable_const s)).pos_part
    refine this.congr (Eventually.of_forall fun y => ?_)
    simp [max_comm]
  exact (h1.const_mul h).add (h2.const_mul p)

lemma p5y_g_right (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ)
    (h p : ℝ) (hh : 0 ≤ h) (hp : 0 ≤ p) (s y : ℝ) (_hsy : s ≤ y) :
    mismatch μ h p s + (y - s) * ((p + h) * (μ (Set.Iic s)).toReal - p) ≤ mismatch μ h p y := by
  unfold mismatch
  have hI : Integrable (fun x => (Set.Iic s).indicator (fun _ => (y - s) * (p + h)) x) μ :=
    (integrable_const _).indicator measurableSet_Iic
  have hpt : ∀ x, h * max 0 (s - x) + p * max 0 (x - s)
      + (Set.Iic s).indicator (fun _ => (y - s) * (p + h)) x - (y - s) * p
        ≤ h * max 0 (y - x) + p * max 0 (x - y) := by
    intro x
    have a1 := mul_le_mul_of_nonneg_left (le_max_right 0 (y - x)) hh
    have a2 := mul_nonneg hp (le_max_left 0 (x - y))
    have a3 := mul_le_mul_of_nonneg_left (le_max_right 0 (x - y)) hp
    have a4 := mul_nonneg hh (le_max_left 0 (y - x))
    by_cases hx : x ≤ s
    · rw [Set.indicator_of_mem (show x ∈ Set.Iic s from hx),
        max_eq_right (by linarith : (0 : ℝ) ≤ s - x), max_eq_left (by linarith : x - s ≤ 0)]
      linarith
    · rw [Set.indicator_of_notMem (show x ∉ Set.Iic s from hx),
        max_eq_left (by linarith [not_le.1 hx] : s - x ≤ 0),
        max_eq_right (by linarith [not_le.1 hx] : (0 : ℝ) ≤ x - s)]
      linarith
  have hmono : ∫ x, (h * max 0 (s - x) + p * max 0 (x - s)
      + (Set.Iic s).indicator (fun _ => (y - s) * (p + h)) x - (y - s) * p) ∂μ
        ≤ ∫ x, (h * max 0 (y - x) + p * max 0 (x - y)) ∂μ :=
    integral_mono (((p5y_int_mis μ hint h p s).add hI).sub (integrable_const ((y - s) * p)))
      (p5y_int_mis μ hint h p y) hpt
  rw [integral_sub, integral_add (p5y_int_mis μ hint h p s) hI,
    integral_indicator_const _ measurableSet_Iic, integral_const, probReal_univ, smul_eq_mul,
    smul_eq_mul, one_mul, measureReal_def] at hmono
  · linarith
  · exact (p5y_int_mis μ hint h p s).add hI
  · exact integrable_const _

lemma p5y_max0_lip (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by
  rw [max_comm 0 a, max_comm 0 b]; exact abs_max_sub_max_le_abs a b 0

lemma p5y_mis_lip (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ)
    (h p : ℝ) (hh : 0 ≤ h) (hp : 0 ≤ p) (s t : ℝ) :
    |mismatch μ h p s - mismatch μ h p t| ≤ (h + p) * |s - t| := by
  unfold mismatch
  rw [← integral_sub (p5y_int_mis μ hint h p s) (p5y_int_mis μ hint h p t)]
  have hb : ∀ x : ℝ, |h * max 0 (s - x) + p * max 0 (x - s)
      - (h * max 0 (t - x) + p * max 0 (x - t))| ≤ (h + p) * |s - t| := by
    intro x
    have k1 := p5y_max0_lip (s - x) (t - x)
    have k2 := p5y_max0_lip (x - s) (x - t)
    have e1 : (s - x) - (t - x) = s - t := by ring
    have e2 : (x - s) - (x - t) = -(s - t) := by ring
    rw [e1] at k1
    rw [e2, abs_neg] at k2
    have e3 : h * max 0 (s - x) + p * max 0 (x - s) - (h * max 0 (t - x) + p * max 0 (x - t)) =
        h * (max 0 (s - x) - max 0 (t - x)) + p * (max 0 (x - s) - max 0 (x - t)) := by ring
    rw [e3]
    calc _ ≤ |h * (max 0 (s - x) - max 0 (t - x))| + |p * (max 0 (x - s) - max 0 (x - t))| :=
          abs_add_le _ _
      _ = h * |max 0 (s - x) - max 0 (t - x)| + p * |max 0 (x - s) - max 0 (x - t)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hh, abs_of_nonneg hp]
      _ ≤ h * |s - t| + p * |s - t| := by gcongr
      _ = (h + p) * |s - t| := by ring
  have := norm_integral_le_of_norm_le_const (μ := μ) (C := (h + p) * |s - t|)
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb x)
  rw [Real.norm_eq_abs] at this
  simpa using this

lemma p5y_mis_convex (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ)
    (h p : ℝ) (hh : 0 ≤ h) (hp : 0 ≤ p) :
    ConvexOn ℝ Set.univ (fun s => mismatch μ h p s) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  unfold mismatch
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((p5y_int_mis μ hint h p x).const_mul a)
      ((p5y_int_mis μ hint h p y).const_mul b)]
  refine integral_mono (p5y_int_mis μ hint h p _)
    (((p5y_int_mis μ hint h p x).const_mul a).add ((p5y_int_mis μ hint h p y).const_mul b))
    (fun ξ => ?_)
  have e1 : max 0 (a * x + b * y - ξ) ≤ a * max 0 (x - ξ) + b * max 0 (y - ξ) := by
    have k1 := mul_le_mul_of_nonneg_left (le_max_right 0 (x - ξ)) ha
    have k2 := mul_le_mul_of_nonneg_left (le_max_right 0 (y - ξ)) hb
    have k3 := mul_nonneg ha (le_max_left 0 (x - ξ))
    have k4 := mul_nonneg hb (le_max_left 0 (y - ξ))
    have hb' : b = 1 - a := by linarith
    subst hb'
    exact max_le (by linarith) (by nlinarith)
  have e2 : max 0 (ξ - (a * x + b * y)) ≤ a * max 0 (ξ - x) + b * max 0 (ξ - y) := by
    have k1 := mul_le_mul_of_nonneg_left (le_max_right 0 (ξ - x)) ha
    have k2 := mul_le_mul_of_nonneg_left (le_max_right 0 (ξ - y)) hb
    have k3 := mul_nonneg ha (le_max_left 0 (ξ - x))
    have k4 := mul_nonneg hb (le_max_left 0 (ξ - y))
    have hb' : b = 1 - a := by linarith
    subst hb'
    exact max_le (by linarith) (by nlinarith)
  have f1 := mul_le_mul_of_nonneg_left e1 hh
  have f2 := mul_le_mul_of_nonneg_left e2 hp
  simp only
  nlinarith

/-! ## C. The score `L_x(r)` -/

section score
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) (m : ℕ)

lemma p5y_T_meas (x : ℝ) :
    Measurable (fun ω => S.D (m - 1) ω + max x (∑ j ∈ Finset.range (m - 1), S.D j ω)) :=
  (p5y_D_meas S _).add (measurable_const.max
    (Finset.measurable_sum _ (fun j _ => p5y_D_meas S j)))

lemma p5y_T_nonneg (hμ : μ (Set.Iio 0) = 0) (x : ℝ) :
    ∀ᵐ ω ∂S.P, 0 ≤ S.D (m - 1) ω + max x (∑ j ∈ Finset.range (m - 1), S.D j ω) := by
  filter_upwards [p5y_demand_nonneg hμ S] with ω hω
  have h1 : 0 ≤ ∑ j ∈ Finset.range (m - 1), S.D j ω := Finset.sum_nonneg (fun j _ => hω j)
  have h2 := le_max_right x (∑ j ∈ Finset.range (m - 1), S.D j ω)
  linarith [hω (m - 1)]

lemma p5y_int (hμ : μ (Set.Iio 0) = 0) (x r : ℝ) :
    Integrable (fun ω => max 0 (r - (S.D (m - 1) ω +
      max x (∑ j ∈ Finset.range (m - 1), S.D j ω)))) S.P := by
  refine Integrable.of_bound (C := max 0 r)
    ((measurable_const.max (measurable_const.sub (p5y_T_meas S m x))).aestronglyMeasurable) ?_
  filter_upwards [p5y_T_nonneg S m hμ x] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
  exact max_le_max le_rfl (by linarith)

/-- Lipschitz bound in the target. -/
lemma p5y_L_lip_r (hμ : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (h p w : ℝ) (hh : 0 ≤ h)
    (hp : 0 ≤ p) (hw : 0 ≤ w) (x r r' : ℝ) :
    |onHandScore S m h p w x r - onHandScore S m h p w x r'| ≤ (h + p + w) * |r - r'| := by
  unfold onHandScore
  have h1 := p5y_mis_lip μ hint h p hh hp r r'
  have h2 : |∫ ω, max 0 (r - (S.D (m - 1) ω + max x (∑ j ∈ Finset.range (m - 1), S.D j ω))) ∂S.P
      - ∫ ω, max 0 (r' - (S.D (m - 1) ω + max x (∑ j ∈ Finset.range (m - 1), S.D j ω))) ∂S.P|
      ≤ |r - r'| := by
    rw [← integral_sub (p5y_int S m hμ x r) (p5y_int S m hμ x r')]
    have := norm_integral_le_of_norm_le_const (μ := S.P) (C := |r - r'|)
      (f := fun ω => max 0 (r - (S.D (m - 1) ω + max x (∑ j ∈ Finset.range (m - 1), S.D j ω)))
        - max 0 (r' - (S.D (m - 1) ω + max x (∑ j ∈ Finset.range (m - 1), S.D j ω))))
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs]
        have := p5y_max0_lip (r - (S.D (m - 1) ω + max x (∑ j ∈ Finset.range (m - 1), S.D j ω)))
          (r' - (S.D (m - 1) ω + max x (∑ j ∈ Finset.range (m - 1), S.D j ω)))
        have e : r - (S.D (m - 1) ω + max x (∑ j ∈ Finset.range (m - 1), S.D j ω)) -
            (r' - (S.D (m - 1) ω + max x (∑ j ∈ Finset.range (m - 1), S.D j ω))) = r - r' := by
          ring
        rwa [e] at this)
    rw [Real.norm_eq_abs] at this
    simpa using this
  set A := ∫ ω, max 0 (r - (S.D (m - 1) ω + max x (∑ j ∈ Finset.range (m - 1), S.D j ω))) ∂S.P
  set B := ∫ ω, max 0 (r' - (S.D (m - 1) ω + max x (∑ j ∈ Finset.range (m - 1), S.D j ω))) ∂S.P
  have e : mismatch μ h p r + w * A - (mismatch μ h p r' + w * B) =
      (mismatch μ h p r - mismatch μ h p r') + w * (A - B) := by ring
  rw [e]
  calc _ ≤ |mismatch μ h p r - mismatch μ h p r'| + |w * (A - B)| := abs_add_le _ _
    _ = |mismatch μ h p r - mismatch μ h p r'| + w * |A - B| := by
        rw [abs_mul, abs_of_nonneg hw]
    _ ≤ (h + p) * |r - r'| + w * |r - r'| := by gcongr
    _ = (h + p + w) * |r - r'| := by ring

lemma p5y_L_cont_r (hμ : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (h p w : ℝ) (hh : 0 ≤ h)
    (hp : 0 ≤ p) (hw : 0 ≤ w) (x : ℝ) :
    Continuous (fun r => onHandScore S m h p w x r) :=
  (LipschitzWith.of_dist_le' (K := h + p + w) (fun a b => by
    simpa only [Real.dist_eq] using p5y_L_lip_r S m hμ hint h p w hh hp hw x a b)).continuous

/-- Lipschitz bound in the on-hand inventory. -/
lemma p5y_L_lip_x (hμ : μ (Set.Iio 0) = 0) (h p w : ℝ) (hw : 0 ≤ w) (x x' r : ℝ) :
    |onHandScore S m h p w x r - onHandScore S m h p w x' r| ≤ w * |x - x'| := by
  unfold onHandScore
  rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hw]
  refine mul_le_mul_of_nonneg_left ?_ hw
  rw [← integral_sub (p5y_int S m hμ x r) (p5y_int S m hμ x' r)]
  have := norm_integral_le_of_norm_le_const (μ := S.P) (C := |x - x'|)
    (f := fun ω => max 0 (r - (S.D (m - 1) ω + max x (∑ j ∈ Finset.range (m - 1), S.D j ω)))
      - max 0 (r - (S.D (m - 1) ω + max x' (∑ j ∈ Finset.range (m - 1), S.D j ω))))
    (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]
      refine (p5y_max0_lip _ _).trans ?_
      have e : r - (S.D (m - 1) ω + max x (∑ j ∈ Finset.range (m - 1), S.D j ω)) -
          (r - (S.D (m - 1) ω + max x' (∑ j ∈ Finset.range (m - 1), S.D j ω))) =
          -(max x (∑ j ∈ Finset.range (m - 1), S.D j ω) -
            max x' (∑ j ∈ Finset.range (m - 1), S.D j ω)) := by ring
      rw [e, abs_neg]
      exact abs_max_sub_max_le_abs _ _ _)
  rw [Real.norm_eq_abs] at this
  simpa using this

lemma p5y_pt_dd (r r' t t' : ℝ) (hr : r' ≤ r) (ht : t ≤ t') :
    max 0 (r - t') - max 0 (r' - t') ≤ max 0 (r - t) - max 0 (r' - t) := by
  simp only [max_def]
  split_ifs <;> linarith

/-- Decreasing differences: more inventory on hand favours the higher target. -/
lemma p5y_L_dd (hμ : μ (Set.Iio 0) = 0) (h p w : ℝ) (hw : 0 ≤ w) (x x' r r' : ℝ)
    (hx : x ≤ x') (hr : r' ≤ r) :
    onHandScore S m h p w x' r - onHandScore S m h p w x' r' ≤
      onHandScore S m h p w x r - onHandScore S m h p w x r' := by
  unfold onHandScore
  have key : ∫ ω, max 0 (r - (S.D (m - 1) ω + max x' (∑ j ∈ Finset.range (m - 1), S.D j ω)))
        ∂S.P - ∫ ω, max 0 (r' - (S.D (m - 1) ω + max x' (∑ j ∈ Finset.range (m - 1),
          S.D j ω))) ∂S.P ≤
      ∫ ω, max 0 (r - (S.D (m - 1) ω + max x (∑ j ∈ Finset.range (m - 1), S.D j ω)))
        ∂S.P - ∫ ω, max 0 (r' - (S.D (m - 1) ω + max x (∑ j ∈ Finset.range (m - 1),
          S.D j ω))) ∂S.P := by
    rw [← integral_sub (p5y_int S m hμ x' r) (p5y_int S m hμ x' r'),
      ← integral_sub (p5y_int S m hμ x r) (p5y_int S m hμ x r')]
    refine integral_mono ((p5y_int S m hμ x' r).sub (p5y_int S m hμ x' r'))
      ((p5y_int S m hμ x r).sub (p5y_int S m hμ x r')) (fun ω => ?_)
    exact p5y_pt_dd r r' _ _ hr (add_le_add le_rfl (max_le_max hx le_rfl))
  have := mul_le_mul_of_nonneg_left key hw
  linarith

/-- Midpoint convexity of the score in the target. -/
lemma p5y_L_mid (hμ : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (h p w : ℝ) (hh : 0 ≤ h)
    (hp : 0 ≤ p) (hw : 0 ≤ w) (x r d : ℝ) :
    onHandScore S m h p w x (r + d) - onHandScore S m h p w x r ≤
      onHandScore S m h p w x (r + d + d) - onHandScore S m h p w x (r + d) := by
  unfold onHandScore
  have hg := (p5y_mis_convex μ hint h p hh hp).2 (Set.mem_univ r) (Set.mem_univ (r + d + d))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hg
  have e : 1 / 2 * r + 1 / 2 * (r + d + d) = r + d := by ring
  rw [e] at hg
  have key : 2 * ∫ ω, max 0 (r + d - (S.D (m - 1) ω + max x (∑ j ∈ Finset.range (m - 1),
        S.D j ω))) ∂S.P ≤
      ∫ ω, max 0 (r - (S.D (m - 1) ω + max x (∑ j ∈ Finset.range (m - 1), S.D j ω))) ∂S.P +
      ∫ ω, max 0 (r + d + d - (S.D (m - 1) ω + max x (∑ j ∈ Finset.range (m - 1),
        S.D j ω))) ∂S.P := by
    rw [← integral_const_mul, ← integral_add (p5y_int S m hμ x r) (p5y_int S m hμ x _)]
    refine integral_mono ((p5y_int S m hμ x _).const_mul 2)
      ((p5y_int S m hμ x r).add (p5y_int S m hμ x _)) (fun ω => ?_)
    simp only
    set t := S.D (m - 1) ω + max x (∑ j ∈ Finset.range (m - 1), S.D j ω)
    simp only [max_def]
    split_ifs <;> linarith
  have := mul_le_mul_of_nonneg_left key hw
  nlinarith

/-- For nonpositive inventory the score is the score at zero inventory. -/
lemma p5y_L_neg (hμ : μ (Set.Iio 0) = 0) (h p w x r : ℝ) (hx : x ≤ 0) :
    onHandScore S m h p w x r = onHandScore S m h p w 0 r := by
  unfold onHandScore
  congr 2
  refine integral_congr_ae ?_
  filter_upwards [p5y_demand_nonneg hμ S] with ω hω
  have h1 : 0 ≤ ∑ j ∈ Finset.range (m - 1), S.D j ω := Finset.sum_nonneg (fun j _ => hω j)
  rw [max_eq_right (hx.trans h1), max_eq_right h1]

/-- Subgradient of `L_0` at `s`, with `T_0 = D_1 + ⋯ + D_m`. -/
lemma p5y_L0_sub (hμ : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (hm : 1 ≤ m) (h p w : ℝ)
    (hh : 0 ≤ h) (hp : 0 ≤ p) (hw : 0 ≤ w) (s r : ℝ) (hsr : s ≤ r) :
    onHandScore S m h p w 0 s + (r - s) * ((p + h) * (μ (Set.Iic s)).toReal - p +
      w * (S.P {ω | ∑ j ∈ Finset.range m, S.D j ω ≤ s}).toReal) ≤
      onHandScore S m h p w 0 r := by
  unfold onHandScore
  have hg := p5y_g_right μ hint h p hh hp s r hsr
  set E := {ω | ∑ j ∈ Finset.range m, S.D j ω ≤ s}
  have hEm : MeasurableSet E :=
    measurableSet_le (Finset.measurable_sum _ (fun j _ => p5y_D_meas S j)) measurable_const
  have hI : Integrable (E.indicator (fun _ => r - s)) S.P :=
    (integrable_const _).indicator hEm
  have key : ∫ ω, max 0 (s - (S.D (m - 1) ω + max 0 (∑ j ∈ Finset.range (m - 1), S.D j ω)))
        ∂S.P + (r - s) * (S.P E).toReal ≤
      ∫ ω, max 0 (r - (S.D (m - 1) ω + max 0 (∑ j ∈ Finset.range (m - 1), S.D j ω))) ∂S.P := by
    have e1 : (r - s) * (S.P E).toReal = ∫ ω, E.indicator (fun _ => r - s) ω ∂S.P := by
      rw [integral_indicator_const _ hEm, smul_eq_mul, measureReal_def, mul_comm]
    rw [e1, ← integral_add (p5y_int S m hμ 0 s) hI]
    refine integral_mono_ae ((p5y_int S m hμ 0 s).add hI) (p5y_int S m hμ 0 r) ?_
    filter_upwards [p5y_demand_nonneg hμ S] with ω hω
    have h1 : 0 ≤ ∑ j ∈ Finset.range (m - 1), S.D j ω := Finset.sum_nonneg (fun j _ => hω j)
    have hsum : S.D (m - 1) ω + max 0 (∑ j ∈ Finset.range (m - 1), S.D j ω) =
        ∑ j ∈ Finset.range m, S.D j ω := by
      rw [max_eq_right h1]
      conv_rhs => rw [show m = (m - 1) + 1 by omega, Finset.sum_range_succ]
      ring
    rw [hsum]
    by_cases hE : ω ∈ E
    · rw [Set.indicator_of_mem hE]
      have : ∑ j ∈ Finset.range m, S.D j ω ≤ s := hE
      rw [max_eq_right (by linarith), max_eq_right (by linarith)]
      linarith
    · rw [Set.indicator_of_notMem hE, add_zero]
      exact max_le_max le_rfl (by linarith)
  have := mul_le_mul_of_nonneg_left key hw
  nlinarith

end score

/-! ## B. Packing facts and the long-run expiry rate `W` -/

lemma p5y_pk_nonneg (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (n : ℕ) :
    0 ≤ packing m n d y := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have pr := packing_recursion m hm d
    by_cases hn : n < m
    · rw [pr.1 y n hn]
    · rw [not_lt] at hn
      rw [pr.2.1 y n hn]
      exact le_max_of_le_left (ih (n - 1) (by omega))

/-- If every window has nonpositive surplus, the packing value is at most zero. -/
lemma p5y_pk_nonpos (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ)
    (hsur : ∀ i, windowSurplus m d y i ≤ 0) (n : ℕ) : packing m n d y ≤ 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have pr := packing_recursion m hm d
    by_cases hn : n < m
    · rw [pr.1 y n hn]
    · rw [not_lt] at hn
      rw [pr.2.1 y n hn]
      exact max_le (ih (n - 1) (by omega))
        (by linarith [ih (n - m) (by omega), hsur (n - m)])

lemma p5y_pk_meas {Ω : Type*} [MeasurableSpace Ω] (m : ℕ) (hm : 1 ≤ m)
    (D : ℕ → Ω → ℝ) (S : Ω → ℝ) (hS : Measurable S) (n : ℕ) (hD : ∀ k < n, Measurable (D k)) :
    Measurable (fun ω => packing m n (fun k => D k ω) (fun _ => S ω)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n m with hn | hn
    · have e : (fun ω => packing m n (fun k => D k ω) (fun _ => S ω)) = fun _ => 0 := by
        funext ω; exact (packing_recursion m hm _).1 _ n hn
      rw [e]; exact measurable_const
    · have e : (fun ω => packing m n (fun k => D k ω) (fun _ => S ω)) = fun ω =>
          max (packing m (n - 1) (fun k => D k ω) (fun _ => S ω))
            (packing m (n - m) (fun k => D k ω) (fun _ => S ω) +
              (S ω - ∑ j ∈ Finset.range m, D (n - m + j) ω)) := by
        funext ω; rw [(packing_recursion m hm _).2.1 _ n hn]; rfl
      rw [e]
      refine (ih _ (by omega) (fun k hk => hD k (by omega))).max
        ((ih _ (by omega) (fun k hk => hD k (by omega))).add
          (hS.sub (Finset.measurable_sum _ (fun j hj => hD _ ?_))))
      rw [Finset.mem_range] at hj
      omega

lemma p5y_pk_lip (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (s t : ℝ) (n : ℕ) :
    |packing m n d (fun _ => s) - packing m n d (fun _ => t)| ≤ n * |s - t| := by
  obtain ⟨h0, h1, -⟩ := packing_recursion m hm d
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n m with hn | hn
    · rw [h0 _ n hn, h0 _ n hn, sub_self, abs_zero]; positivity
    · rw [h1 _ n hn, h1 _ n hn]
      have ha := ih (n - 1) (by omega)
      have hb := ih (n - m) (by omega)
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hc1 : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
      have hc2 : ((n - m : ℕ) : ℝ) + 1 ≤ n := by rw [Nat.cast_sub hn]; linarith
      have habs := abs_nonneg (s - t)
      refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
      · nlinarith
      · simp only [windowSurplus]
        rw [abs_le] at hb ⊢
        have h3 := neg_abs_le (s - t)
        have h4 := le_abs_self (s - t)
        have h5 : ((n - m : ℕ) : ℝ) * |s - t| + |s - t| ≤ n * |s - t| := by nlinarith
        constructor <;> linarith [hb.1, hb.2]

lemma p5y_pk_succ_ge (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (n : ℕ) :
    packing m n d y ≤ packing m (n + 1) d y := by
  have pr := packing_recursion m hm d
  rcases Nat.lt_or_ge (n + 1) m with h1 | h1
  · rw [pr.1 y n (by omega), pr.1 y (n + 1) h1]
  · rw [pr.2.1 y (n + 1) h1, show n + 1 - 1 = n by omega]; exact le_max_left _ _

lemma p5y_pk_mono_n (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (k n : ℕ) (hkn : k ≤ n) :
    packing m k d y ≤ packing m n d y := by
  induction n with
  | zero => rw [Nat.le_zero.1 hkn]
  | succ n ih =>
    rcases Nat.lt_or_ge k (n + 1) with h | h
    · exact (ih (by omega)).trans (p5y_pk_succ_ge m hm d y n)
    · rw [show k = n + 1 by omega]

/-- Raising a constant target from `s` to `s'` raises `P_n` by at most `s' - s` per window
whose demand is below `s'`. -/
lemma p5y_count (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (s s' : ℝ) (hss : s ≤ s') : ∀ n,
    packing m n d (fun _ => s') - packing m n d (fun _ => s) ≤
      (s' - s) * ∑ k ∈ Finset.range n,
        (if ∑ j ∈ Finset.range m, d (k + j) < s' then (1 : ℝ) else 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have pr := packing_recursion m hm d
  set C : ℕ → ℝ := fun k => ∑ t ∈ Finset.range k,
    (if ∑ j ∈ Finset.range m, d (t + j) < s' then (1 : ℝ) else 0) with hC
  have hK : ∀ k, 0 ≤ C k := fun k => Finset.sum_nonneg (fun t _ => by split_ifs <;> norm_num)
  have hKmono : ∀ k l, k ≤ l → C k ≤ C l := fun k l hkl =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hkl)
      (fun t _ _ => by split_ifs <;> norm_num)
  have hds : 0 ≤ s' - s := by linarith
  show packing m n d (fun _ => s') - packing m n d (fun _ => s) ≤ (s' - s) * C n
  rcases Nat.lt_or_ge n m with hn | hn
  · rw [pr.1 _ n hn, pr.1 _ n hn, sub_self]
    exact mul_nonneg hds (hK n)
  · rw [pr.2.1 _ n hn, pr.2.1 _ n hn]
    have hA : packing m (n - 1) d (fun _ => s') - packing m (n - 1) d (fun _ => s) ≤
        (s' - s) * C (n - 1) := ih (n - 1) (by omega)
    have hB : packing m (n - m) d (fun _ => s') - packing m (n - m) d (fun _ => s) ≤
        (s' - s) * C (n - m) := ih (n - m) (by omega)
    have hK1 := mul_le_mul_of_nonneg_left (hKmono (n - 1) n (by omega)) hds
    simp only [windowSurplus]
    by_cases hex : ∑ j ∈ Finset.range m, d (n - m + j) < s'
    · have hKB : C (n - m) + 1 ≤ C n := by
        have e : C (n - m + 1) = C (n - m) + 1 := by
          simp only [hC, Finset.sum_range_succ, if_pos hex]
        linarith [hKmono (n - m + 1) n (by omega)]
      have hK2 := mul_le_mul_of_nonneg_left hKB hds
      refine (max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
      · linarith
      · nlinarith
    · push Not at hex
      have hmono := p5y_pk_mono_n m hm d (fun _ => s') (n - m) (n - 1) (by omega)
      rw [max_eq_left (by linarith)]
      have := le_max_left (packing m (n - 1) d (fun _ => s))
        (packing m (n - m) d (fun _ => s) + (s - ∑ j ∈ Finset.range m, d (n - m + j)))
      linarith

/-- Passing a bound on block differences to the limit. -/
lemma p5y_lim_le (A B : ℕ → ℝ) (a b c K : ℝ) (hA : Tendsto (fun n : ℕ => A n / n) atTop (𝓝 a))
    (hB : Tendsto (fun n : ℕ => B n / n) atTop (𝓝 b))
    (hn : ∀ n : ℕ, 1 ≤ n → A n - B n ≤ n * c + K) : a - b ≤ c := by
  have hR : Tendsto (fun n : ℕ => c + K * (1 / (n : ℝ))) atTop (𝓝 (c + K * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_one_div_atTop_nhds_zero_nat)
  rw [mul_zero, add_zero] at hR
  refine le_of_tendsto_of_tendsto (hA.sub hB) hR ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have := hn n hn1
  rw [← sub_div, div_le_iff₀ hnpos]
  have e : (c + K * (1 / (n : ℝ))) * n = n * c + K := by field_simp
  rw [e]; exact this

/-- Boxes of consecutive demands: measurability and product formula. -/
theorem p5y_box {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) (F : ℕ → MeasurableSpace Ω) (hFmono : Monotone F)
    (D : ℕ → Ω → ℝ) (hDF : ∀ n, Measurable[F (n + 1)] (D n)) (hFle : ∀ n, F n ≤ mΩ)
    (hind : ∀ n, Indep (MeasurableSpace.comap (D n) inferInstance) (F n) P)
    (hlaw : ∀ n, P.map (D n) = μ) (A : ℕ → Set ℝ) (hA : ∀ i, MeasurableSet (A i)) (n : ℕ) :
    MeasurableSet[F n] {ω | ∀ i < n, D i ω ∈ A i} ∧
      P {ω | ∀ i < n, D i ω ∈ A i} = ∏ i ∈ Finset.range n, μ (A i) := by
  induction n with
  | zero =>
    have e : {ω : Ω | ∀ i < 0, D i ω ∈ A i} = Set.univ := by
      ext ω; simp
    rw [e]
    exact ⟨MeasurableSet.univ, by simp⟩
  | succ n ih =>
    have hset : {ω | ∀ i < n + 1, D i ω ∈ A i} = D n ⁻¹' A n ∩ {ω | ∀ i < n, D i ω ∈ A i} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · intro hω
        exact ⟨hω n (by omega), fun i hi => hω i (by omega)⟩
      · rintro ⟨h1, h2⟩ i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact h2 i hi
        · exact h1
    rw [hset]
    refine ⟨(hDF n (hA n)).inter (hFmono (Nat.le_succ n) _ ih.1), ?_⟩
    have hDm : Measurable (D n) := (hDF n).mono (hFle (n + 1)) le_rfl
    have hc : MeasurableSet[MeasurableSpace.comap (D n) inferInstance] (D n ⁻¹' A n) :=
      ⟨A n, hA n, rfl⟩
    rw [(Indep_iff _ _ _).1 (hind n) _ _ hc ih.1, ih.2, Finset.prod_range_succ,
      ← Measure.map_apply hDm (hA n), hlaw n, mul_comm]

/-- The first `L` demands have law `μ^L`. -/
theorem p5y_law_pi {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (F : ℕ → MeasurableSpace Ω) (hFmono : Monotone F)
    (D : ℕ → Ω → ℝ) (hDF : ∀ n, Measurable[F (n + 1)] (D n)) (hFle : ∀ n, F n ≤ mΩ)
    (hind : ∀ n, Indep (MeasurableSpace.comap (D n) inferInstance) (F n) P)
    (hlaw : ∀ n, P.map (D n) = μ) (L : ℕ) :
    P.map (fun ω (i : Fin L) => D i ω) = Measure.pi (fun _ : Fin L => μ) := by
  have hDm : ∀ n, Measurable (D n) := fun n => (hDF n).mono (hFle (n + 1)) le_rfl
  have hV : Measurable (fun ω (i : Fin L) => D i ω) := measurable_pi_lambda _ (fun i => hDm i)
  refine (Measure.pi_eq (fun s hs => ?_)).symm
  rw [Measure.map_apply hV (MeasurableSet.univ_pi hs)]
  set A : ℕ → Set ℝ := fun i => if h : i < L then s ⟨i, h⟩ else Set.univ with hA_def
  have hA : ∀ i, MeasurableSet (A i) := fun i => by
    simp only [hA_def]
    split_ifs with h
    · exact hs _
    · exact MeasurableSet.univ
  have hpre : (fun ω (i : Fin L) => D i ω) ⁻¹' Set.univ.pi s = {ω | ∀ i < L, D i ω ∈ A i} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_ofPred_eq, hA_def]
    constructor
    · intro hω i hi
      rw [dif_pos hi]
      exact hω ⟨i, hi⟩
    · intro hω i
      have := hω i i.isLt
      rwa [dif_pos i.isLt] at this
  rw [hpre, (p5y_box P μ F hFmono D hDF hFle hind hlaw A hA L).2,
    ← Fin.prod_univ_eq_prod_range (fun i => μ (A i)) L]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  simp only [hA_def, dif_pos i.isLt]

/-- The demands `D_k, ..., D_{k+L-1}` have law `μ^L` in every environment. -/
lemma p5y_law_block {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) (k L : ℕ) :
    S.P.map (fun ω (j : Fin L) => S.D (k + j) ω) = Measure.pi (fun _ : Fin L => μ) :=
  p5y_law_pi S.P μ (fun n => S.𝓕 (k + n)) (fun a b hab => S.𝓕.mono (by omega))
    (fun n => S.D (k + n)) (fun n => (S.meas (k + n)).mono (S.𝓕.mono (by omega)) le_rfl)
    (fun n => S.𝓕.le _) (fun n => S.indep (k + n)) (fun n => S.law (k + n)) L

/-- Every window sum has the law of the first one. -/
lemma p5y_window_law {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) (m k : ℕ)
    (A : Set ℝ) (hA : MeasurableSet A) :
    S.P {ω | ∑ j ∈ Finset.range m, S.D (k + j) ω ∈ A} =
      S.P {ω | ∑ j ∈ Finset.range m, S.D j ω ∈ A} := by
  have hf : Measurable (fun x : Fin m → ℝ => ∑ j, x j) :=
    Finset.measurable_sum _ (fun j _ => measurable_pi_apply j)
  have key : ∀ k', S.P {ω | ∑ j ∈ Finset.range m, S.D (k' + j) ω ∈ A} =
      Measure.pi (fun _ : Fin m => μ) ((fun x : Fin m → ℝ => ∑ j, x j) ⁻¹' A) := by
    intro k'
    have hV : Measurable (fun ω (j : Fin m) => S.D (k' + j) ω) :=
      measurable_pi_lambda _ (fun j => p5y_D_meas S _)
    rw [← p5y_law_block S k' m, Measure.map_apply hV (hf hA)]
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    rw [Fin.sum_univ_eq_sum_range (fun j => S.D (k' + j) ω) m]
  rw [key k]
  have h0 := key 0
  simp only [zero_add] at h0
  exact h0.symm

section rate
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ)

lemma p5y_int_packing (hμ : μ (Set.Iio 0) = 0) (m : ℕ) (hm : 1 ≤ m) (n : ℕ) (σ : ℝ) :
    Integrable (fun ω => packing m n (fun k => S.D k ω) (fun _ => σ)) S.P := by
  have hmeas : Measurable (fun ω => packing m n (fun k => S.D k ω) (fun _ => σ)) :=
    p5y_pk_meas m hm (fun k ω => S.D k ω) (fun _ => σ) measurable_const n
      (fun k _ => p5y_D_meas S k)
  refine Integrable.of_bound hmeas.aestronglyMeasurable (n * |σ|) ?_
  filter_upwards [p5y_demand_nonneg hμ S] with ω hω
  have h0 : packing m n (fun k => S.D k ω) (fun _ => 0) = 0 := by
    refine le_antisymm (p5y_pk_nonpos m hm _ _ (fun i => ?_) n) (p5y_pk_nonneg m hm _ _ n)
    simp only [windowSurplus]
    linarith [Finset.sum_nonneg (fun j (_ : j ∈ Finset.range m) => hω (i + j))]
  have h1 := p5y_pk_lip m hm (fun k => S.D k ω) σ 0 n
  rw [h0, sub_zero, sub_zero] at h1
  rw [Real.norm_eq_abs]; exact h1

/-- `W(s') - W(s) ≤ (s' - s) P(D_1 + ⋯ + D_m < s')`. -/
lemma p5y_W_count (hμ : μ (Set.Iio 0) = 0) (m : ℕ) (hm : 1 ≤ m) (W : ℝ → ℝ)
    (hW : ∀ σ, 0 ≤ σ → Tendsto (fun n : ℕ =>
      (∫ ω, packing m n (fun k => S.D k ω) (fun _ => σ) ∂S.P) / n) atTop (𝓝 (W σ)))
    (s s' : ℝ) (hs : 0 ≤ s) (hss : s ≤ s') :
    W s' - W s ≤ (s' - s) * (S.P {ω | ∑ j ∈ Finset.range m, S.D j ω < s'}).toReal := by
  refine p5y_lim_le _ _ _ _ _ 0 (hW s' (hs.trans hss)) (hW s hs) (fun n _ => ?_)
  rw [add_zero, ← integral_sub (p5y_int_packing S hμ m hm n s') (p5y_int_packing S hμ m hm n s)]
  have hZm : ∀ t, Measurable (fun ω => ∑ j ∈ Finset.range m, S.D (t + j) ω) := fun t =>
    Finset.measurable_sum _ (fun j _ => p5y_D_meas S _)
  have hind : ∀ t, Integrable (fun ω =>
      if ∑ j ∈ Finset.range m, S.D (t + j) ω < s' then (1 : ℝ) else 0) S.P := fun t =>
    Integrable.of_bound ((Measurable.ite (measurableSet_lt (hZm t) measurable_const)
      measurable_const measurable_const).aestronglyMeasurable) 1
      (ae_of_all _ (fun ω => by split_ifs <;> norm_num))
  have hint : Integrable (fun ω => (s' - s) * ∑ t ∈ Finset.range n,
      (if ∑ j ∈ Finset.range m, S.D (t + j) ω < s' then (1 : ℝ) else 0)) S.P :=
    (integrable_finsetSum _ (fun t _ => hind t)).const_mul _
  have hle : ∫ ω, (packing m n (fun k => S.D k ω) (fun _ => s') -
      packing m n (fun k => S.D k ω) (fun _ => s)) ∂S.P ≤
      ∫ ω, (s' - s) * ∑ t ∈ Finset.range n,
        (if ∑ j ∈ Finset.range m, S.D (t + j) ω < s' then (1 : ℝ) else 0) ∂S.P :=
    integral_mono ((p5y_int_packing S hμ m hm n s').sub (p5y_int_packing S hμ m hm n s)) hint
      (fun ω => p5y_count m hm (fun k => S.D k ω) s s' hss n)
  refine hle.trans (le_of_eq ?_)
  rw [integral_const_mul, integral_finsetSum _ (fun t _ => hind t)]
  have e : ∀ t ∈ Finset.range n, ∫ ω, (if ∑ j ∈ Finset.range m, S.D (t + j) ω < s'
      then (1 : ℝ) else 0) ∂S.P = (S.P {ω | ∑ j ∈ Finset.range m, S.D j ω < s'}).toReal := by
    intro t _
    have e1 : (fun ω => if ∑ j ∈ Finset.range m, S.D (t + j) ω < s' then (1 : ℝ) else 0) =
        Set.indicator {ω | ∑ j ∈ Finset.range m, S.D (t + j) ω < s'} 1 := by
      funext ω; simp [Set.indicator_apply]
    rw [e1, integral_indicator_one (measurableSet_lt (hZm t) measurable_const),
      measureReal_def]
    have := p5y_window_law S m t (Set.Iio s') measurableSet_Iio
    simp only [Set.mem_Iio] at this
    rw [this]
  rw [Finset.sum_congr rfl e, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

end rate

/-- The long-run expiry rate of a constant target. -/
noncomputable def p5yW {μ : Measure ℝ} (S : DemandEnv μ) (m : ℕ) (σ : ℝ) : ℝ :=
  limUnder atTop (fun n : ℕ => (∫ ω, packing m n (fun k => S.D k ω) (fun _ => σ) ∂S.P) / n)

lemma p5y_W_spec {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) (S : DemandEnv μ) (σ : ℝ) (hσ : 0 ≤ σ) :
    Tendsto (fun n : ℕ => (∫ ω, packing m n (fun k => S.D k ω) (fun _ => σ) ∂S.P) / n)
        atTop (𝓝 (p5yW S m σ)) ∧
      avgCost S m h p w (fun _ _ => σ) = ENNReal.ofReal (mismatch μ h p σ + w * p5yW S m σ) := by
  obtain ⟨W, hWl, hWc⟩ := base_stock_average_cost μ hμ hint m hm h p w hh hp hw S σ hσ
  have e : p5yW S m σ = W := hWl.limUnder_eq
  rw [e]
  exact ⟨hWl, hWc⟩

lemma p5y_W_nonneg {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (S : DemandEnv μ) (σ : ℝ) (hσ : 0 ≤ σ) :
    0 ≤ p5yW S m σ := by
  have hl := (p5y_W_spec hμ hint m hm 1 1 0 one_pos one_pos le_rfl S σ hσ).1
  refine ge_of_tendsto hl (Eventually.of_forall (fun n => ?_))
  exact div_nonneg (integral_nonneg (fun ω => p5y_pk_nonneg m hm _ _ n)) (Nat.cast_nonneg n)

lemma p5y_mis_nonneg (μ : Measure ℝ) (h p : ℝ) (hh : 0 ≤ h) (hp : 0 ≤ p) (s : ℝ) :
    0 ≤ mismatch μ h p s := by
  unfold mismatch
  exact integral_nonneg (fun x => add_nonneg (mul_nonneg hh (le_max_left _ _))
    (mul_nonneg hp (le_max_left _ _)))

lemma p5y_menu_le_avg (μ : Measure ℝ) (m : ℕ) (h p w : ℝ) (S : DemandEnv μ) (s : ℝ) :
    menuCost μ m h p w 1 ≤ avgCost S m h p w (fun _ _ => s) := by
  unfold menuCost
  exact iInf_le_of_le S (iInf_le_of_le {s} (iInf_le_of_le (Finset.card_singleton s).le
    (iInf_le_of_le ⟨fun _ _ => s, fun _ => measurable_const⟩
      (iInf_le_of_le (fun _ _ => Finset.mem_singleton_self s) le_rfl))))

/-- Optimality of `s` among constant targets in real terms. -/
lemma p5y_opt_real {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) (S : DemandEnv μ) (s : ℝ) (hs : 0 ≤ s)
    (hbest : avgCost S m h p w (fun _ _ => s) = menuCost μ m h p w 1) (s' : ℝ) (hs' : 0 ≤ s') :
    mismatch μ h p s + w * p5yW S m s ≤ mismatch μ h p s' + w * p5yW S m s' := by
  have h1 := p5y_menu_le_avg μ m h p w S s'
  rw [← hbest, (p5y_W_spec hμ hint m hm h p w hh hp hw S s hs).2,
    (p5y_W_spec hμ hint m hm h p w hh hp hw S s' hs').2] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (p5y_mis_nonneg μ h p hh.le hp.le s')
    (mul_nonneg hw (p5y_W_nonneg hμ hint m hm S s' hs')))).1 h1

/-! ## B3. The marginal saving `β` is at most `w P(D_1 + ⋯ + D_m ≤ s_*) ≤ λ` -/

lemma p5y_g_left (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ)
    (h p : ℝ) (hh : 0 ≤ h) (hp : 0 ≤ p) (s y : ℝ) (_hys : y ≤ s) :
    mismatch μ h p s + (y - s) * ((p + h) * (μ (Set.Iio s)).toReal - p) ≤ mismatch μ h p y := by
  unfold mismatch
  have hI : Integrable (fun x => (Set.Iio s).indicator (fun _ => (y - s) * (p + h)) x) μ :=
    (integrable_const _).indicator measurableSet_Iio
  have hpt : ∀ x, h * max 0 (s - x) + p * max 0 (x - s)
      + (Set.Iio s).indicator (fun _ => (y - s) * (p + h)) x - (y - s) * p
        ≤ h * max 0 (y - x) + p * max 0 (x - y) := by
    intro x
    have a1 := mul_le_mul_of_nonneg_left (le_max_right 0 (y - x)) hh
    have a2 := mul_nonneg hp (le_max_left 0 (x - y))
    have a3 := mul_le_mul_of_nonneg_left (le_max_right 0 (x - y)) hp
    have a4 := mul_nonneg hh (le_max_left 0 (y - x))
    by_cases hx : x < s
    · rw [Set.indicator_of_mem (show x ∈ Set.Iio s from hx),
        max_eq_right (by linarith : (0 : ℝ) ≤ s - x), max_eq_left (by linarith : x - s ≤ 0)]
      linarith
    · rw [Set.indicator_of_notMem (show x ∉ Set.Iio s from hx),
        max_eq_left (by linarith [not_lt.1 hx] : s - x ≤ 0),
        max_eq_right (by linarith [not_lt.1 hx] : (0 : ℝ) ≤ x - s)]
      linarith
  have hmono : ∫ x, (h * max 0 (s - x) + p * max 0 (x - s)
      + (Set.Iio s).indicator (fun _ => (y - s) * (p + h)) x - (y - s) * p) ∂μ
        ≤ ∫ x, (h * max 0 (y - x) + p * max 0 (x - y)) ∂μ :=
    integral_mono (((p5y_int_mis μ hint h p s).add hI).sub (integrable_const ((y - s) * p)))
      (p5y_int_mis μ hint h p y) hpt
  rw [integral_sub, integral_add (p5y_int_mis μ hint h p s) hI,
    integral_indicator_const _ measurableSet_Iio, integral_const, probReal_univ, smul_eq_mul,
    smul_eq_mul, one_mul, measureReal_def] at hmono
  · linarith
  · exact (p5y_int_mis μ hint h p s).add hI
  · exact integrable_const _

lemma p5y_cdf_map {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → ℝ) (hZ : Measurable Z) (x : ℝ) :
    haveI := Measure.isProbabilityMeasure_map (μ := P) hZ.aemeasurable
    cdf (P.map Z) x = (P {ω | Z ω ≤ x}).toReal := by
  haveI := Measure.isProbabilityMeasure_map (μ := P) hZ.aemeasurable
  rw [cdf_eq_real, measureReal_def, Measure.map_apply hZ measurableSet_Iic]
  rfl

/-- Right limits of `P(Z ≤ s + ε)`. -/
lemma p5y_right_lim {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → ℝ) (hZ : Measurable Z) (s : ℝ) :
    Tendsto (fun ε => (P {ω | Z ω ≤ s + ε}).toReal) (𝓝[>] 0) (𝓝 (P {ω | Z ω ≤ s}).toReal) := by
  haveI := Measure.isProbabilityMeasure_map (μ := P) hZ.aemeasurable
  have hrc : ContinuousWithinAt (cdf (P.map Z)) (Set.Ici s) s := (cdf (P.map Z)).right_continuous s
  have hmap : Tendsto (fun ε : ℝ => s + ε) (𝓝[>] 0) (𝓝[≥] s) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun ε : ℝ => s + ε) (𝓝 0) (𝓝 (s + 0)) := tendsto_const_nhds.add tendsto_id
      rw [add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      simp only [Set.mem_Ici]
      have : (0 : ℝ) < ε := hε
      linarith
  have := hrc.tendsto.comp hmap
  rw [p5y_cdf_map P Z hZ s] at this
  refine this.congr (fun ε => ?_)
  simp only [Function.comp]
  rw [p5y_cdf_map P Z hZ]

/-- Step B: `β ≤ w P(D_1 + ⋯ + D_m ≤ s_*)` at a best constant target `s_*`. -/
lemma p5y_beta_bound {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (M : ℝ)
    (hM : ∀ a b : ℝ, a ≤ b → (μ (Set.Ioc a b)).toReal ≤ M * (b - a))
    (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p) (hw : 0 ≤ w)
    (S : DemandEnv μ) (s : ℝ) (hs : 0 ≤ s)
    (hbest : avgCost S m h p w (fun _ _ => s) = menuCost μ m h p w 1) :
    p - (p + h) * (μ (Set.Iic s)).toReal ≤
      w * (S.P {ω | ∑ j ∈ Finset.range m, S.D j ω ≤ s}).toReal := by
  set Z : S.Ω → ℝ := fun ω => ∑ j ∈ Finset.range m, S.D j ω with hZdef
  have hZ : Measurable Z := Finset.measurable_sum _ (fun j _ => p5y_D_meas S j)
  have key : ∀ ε, 0 < ε → p - (p + h) * (μ (Set.Iic s)).toReal - (p + h) * M * ε ≤
      w * (S.P {ω | Z ω ≤ s + ε}).toReal := by
    intro ε hε
    have hopt := p5y_opt_real hμ hint m hm h p w hh hp hw S s hs hbest (s + ε) (by linarith)
    have hg := p5y_g_left μ hint h p hh.le hp.le (s + ε) s (by linarith)
    have hW := p5y_W_count S hμ m hm (p5yW S m)
      (fun σ hσ => (p5y_W_spec hμ hint m hm h p w hh hp hw S σ hσ).1) s (s + ε) hs (by linarith)
    have hF1 : (μ (Set.Iio (s + ε))).toReal ≤ (μ (Set.Iic s)).toReal + M * ε := by
      calc (μ (Set.Iio (s + ε))).toReal ≤ (μ (Set.Iic (s + ε))).toReal :=
            ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.Iio_subset_Iic_self)
        _ ≤ (μ (Set.Iic s)).toReal + M * (s + ε - s) := p5y_F_lip μ M hM s (s + ε) (by linarith)
        _ = _ := by ring
    have hP : (S.P {ω | Z ω < s + ε}).toReal ≤ (S.P {ω | Z ω ≤ s + ε}).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (fun ω (hω : Z ω < s + ε) =>
        (le_of_lt hω : Z ω ≤ s + ε)))
    rw [show s + ε - s = ε by ring] at hW
    have hW' := mul_le_mul_of_nonneg_left hW hw
    have h1 : ε * (p - (p + h) * (μ (Set.Iio (s + ε))).toReal) ≤
        ε * (w * (S.P {ω | Z ω < s + ε}).toReal) := by
      have e : w * (ε * (S.P {ω | Z ω < s + ε}).toReal) =
          ε * (w * (S.P {ω | Z ω < s + ε}).toReal) := by ring
      nlinarith
    have h2 := le_of_mul_le_mul_left h1 hε
    have h3 := mul_le_mul_of_nonneg_left hF1 (by linarith : (0 : ℝ) ≤ p + h)
    have h4 := mul_le_mul_of_nonneg_left hP hw
    nlinarith
  have hlim1 : Tendsto (fun ε : ℝ => p - (p + h) * (μ (Set.Iic s)).toReal - (p + h) * M * ε)
      (𝓝[>] 0) (𝓝 (p - (p + h) * (μ (Set.Iic s)).toReal - (p + h) * M * 0)) :=
    ((continuous_const.sub (continuous_const.mul continuous_id)).tendsto 0).mono_left
      nhdsWithin_le_nhds
  rw [mul_zero, sub_zero] at hlim1
  have hlim2 := (p5y_right_lim S.P Z hZ s).const_mul w
  exact le_of_tendsto_of_tendsto hlim1 hlim2
    (eventually_nhdsWithin_of_forall (fun ε hε => key ε hε))

/-- `w P(D_1 + ⋯ + D_m ≤ s) ≤ λ` for `s ≤ z`. -/
lemma p5y_wP_le_lam {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (m : ℕ) (hm : 1 ≤ m) (w : ℝ) (hw : 0 ≤ w) (S : DemandEnv μ) (s z : ℝ) (hsz : s ≤ z) :
    w * (S.P {ω | ∑ j ∈ Finset.range m, S.D j ω ≤ s}).toReal ≤
      w * (S.P {ω | ∑ j ∈ Finset.range (m - 1), S.D j ω ≤ z}).toReal := by
  refine mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono_ae ?_)) hw
  filter_upwards [p5y_demand_nonneg hμ S] with ω hω
  intro (hle : ∑ j ∈ Finset.range m, S.D j ω ≤ s)
  show ∑ j ∈ Finset.range (m - 1), S.D j ω ≤ z
  have e : ∑ j ∈ Finset.range m, S.D j ω = ∑ j ∈ Finset.range (m - 1), S.D j ω + S.D (m - 1) ω := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, Finset.sum_range_succ]
  rw [e] at hle
  linarith [hω (m - 1)]

/-! ## D. The count rule and the argmin rule -/

lemma p5y_level_succ (s Δ : ℝ) (K i : ℕ) :
    countLevel s Δ K (i + 1) = countLevel s Δ K i + 2 * Δ / (2 * (K : ℝ) - 1) := by
  unfold countLevel; push_cast; ring

lemma p5y_level_mono (s Δ : ℝ) (hΔ : 0 ≤ Δ) (K : ℕ) (hK : 1 ≤ K) :
    Monotone (countLevel s Δ K) := by
  intro i j hij
  unfold countLevel
  have hK' : (0 : ℝ) < 2 * (K : ℝ) - 1 := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
  have : 2 * (i : ℝ) * Δ ≤ 2 * (j : ℝ) * Δ := by nlinarith
  have := div_le_div_of_nonneg_right this hK'.le
  linarith

lemma p5y_level_mem (s Δ : ℝ) (hΔ : 0 ≤ Δ) (K : ℕ) (hK : 1 ≤ K) (j : ℕ) (hj : j ≤ K - 1) :
    countLevel s Δ K j ∈ Set.Icc s (s + Δ) := by
  unfold countLevel
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hK' : (0 : ℝ) < 2 * (K : ℝ) - 1 := by linarith
  have hj' : (j : ℝ) ≤ K - 1 := by
    have : ((K - 1 : ℕ) : ℝ) = K - 1 := by rw [Nat.cast_sub hK]; simp
    rw [← this]; exact_mod_cast hj
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  constructor
  · have : 0 ≤ 2 * (j : ℝ) * Δ / (2 * (K : ℝ) - 1) := by positivity
    linarith
  · have : 2 * (j : ℝ) * Δ / (2 * (K : ℝ) - 1) ≤ Δ := by
      rw [div_le_iff₀ hK']
      nlinarith
    linarith

lemma p5y_countRule_mono {μ : Measure ℝ} (S : DemandEnv μ) (m : ℕ) (h p w s Δ : ℝ)
    (hΔ : 0 ≤ Δ) (K : ℕ) (hK : 1 ≤ K) : Monotone (countRule S m h p w s Δ K) := by
  classical
  intro x x' hx
  unfold countRule
  refine p5y_level_mono s Δ hΔ K hK (Finset.card_le_card (fun i hi => ?_))
  rw [Finset.mem_filter] at hi ⊢
  obtain ⟨hi1, y, hy, hlt⟩ := hi
  exact ⟨hi1, y, ⟨hy.1, lt_of_lt_of_le hy.2 hx⟩, hlt⟩

lemma p5y_card_le (P : ℕ → Prop) [DecidablePred P] (K : ℕ) :
    ((Finset.Icc 1 (K - 1)).filter P).card ≤ K - 1 := by
  have := Finset.card_filter_le (Finset.Icc 1 (K - 1)) P
  rw [Nat.card_Icc] at this
  omega

lemma p5y_countRule_mem {μ : Measure ℝ} (S : DemandEnv μ) (m : ℕ) (h p w s Δ : ℝ)
    (hΔ : 0 ≤ Δ) (K : ℕ) (hK : 1 ≤ K) (x : ℝ) :
    countRule S m h p w s Δ K x ∈ Set.Icc s (s + Δ) := by
  unfold countRule
  classical
  exact p5y_level_mem s Δ hΔ K hK _ (p5y_card_le _ K)

/-- A sequence that decreases up to `j` and increases after it is smallest at `j`. -/
lemma p5y_seq_min (f : ℕ → ℝ) (j n : ℕ) (_hjn : j ≤ n)
    (hdown : ∀ i, 1 ≤ i → i ≤ j → f i ≤ f (i - 1))
    (hup : ∀ i, j < i → i ≤ n → f (i - 1) ≤ f i) : ∀ k ≤ n, f j ≤ f k := by
  have hA : ∀ d, j + d ≤ n → f j ≤ f (j + d) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have h1 := ih (by omega)
      have h2 := hup (j + (d + 1)) (by omega) hd
      rw [show j + (d + 1) - 1 = j + d by omega] at h2
      linarith
  have hB : ∀ d, d ≤ j → f j ≤ f (j - d) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have h1 := ih (by omega)
      have h2 := hdown (j - d) (by omega) (by omega)
      rw [show j - d - 1 = j - (d + 1) by omega] at h2
      linarith
  intro k hk
  rcases le_total j k with hjk | hkj
  · have := hA (k - j) (by omega)
    rwa [show j + (k - j) = k by omega] at this
  · have := hB (j - k) (by omega)
    rwa [show j - (j - k) = k by omega] at this

/-- Iterated monotonicity of score differences in the index. -/
lemma p5y_diff_mono (d : ℕ → ℝ) (hd : ∀ i, 1 ≤ i → d i ≤ d (i + 1)) :
    ∀ i i', 1 ≤ i' → i' ≤ i → d i' ≤ d i := by
  intro i i' hi' hii
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hii
  induction k with
  | zero => simp
  | succ k ih =>
    have := hd (i' + k) (by omega)
    rw [← add_assoc]
    exact (ih (by omega)).trans this

/-- Step 1 for the count rule: the cutoffs select a minimizer of the score over the menu. -/
lemma p5y_countRule_min {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (S : DemandEnv μ) (m : ℕ) (h p w s Δ : ℝ) (hh : 0 ≤ h)
    (hp : 0 ≤ p) (hw : 0 ≤ w) (K : ℕ)
    (h0 : onHandScore S m h p w 0 (countLevel s Δ K 0) ≤
      onHandScore S m h p w 0 (countLevel s Δ K 1))
    (x : ℝ) (hx : 0 ≤ x) (k : ℕ) (hk : k ≤ K - 1) (hΔ : 0 ≤ Δ) (hK : 1 ≤ K) :
    onHandScore S m h p w x (countRule S m h p w s Δ K x) ≤
      onHandScore S m h p w x (countLevel s Δ K k) := by
  classical
  set L := fun y r => onHandScore S m h p w y r with hL
  set dd : ℕ → ℝ → ℝ := fun i y => L y (countLevel s Δ K i) - L y (countLevel s Δ K (i - 1))
    with hdd
  -- (a) antitone in the inventory
  have ha : ∀ i, 1 ≤ i → ∀ y y', y ≤ y' → dd i y' ≤ dd i y := by
    intro i hi y y' hyy
    exact p5y_L_dd S m hμ h p w hw y y' _ _ hyy
      (p5y_level_mono s Δ hΔ K hK (Nat.sub_le i 1))
  -- (b) nondecreasing in the index
  have hb : ∀ y, ∀ i, 1 ≤ i → dd i y ≤ dd (i + 1) y := by
    intro y i hi
    simp only [hdd, hL]
    have e1 : countLevel s Δ K i = countLevel s Δ K (i - 1) + 2 * Δ / (2 * (K : ℝ) - 1) := by
      rw [← p5y_level_succ, Nat.sub_add_cancel hi]
    have e2 : countLevel s Δ K (i + 1) = countLevel s Δ K (i - 1) + 2 * Δ / (2 * (K : ℝ) - 1)
        + 2 * Δ / (2 * (K : ℝ) - 1) := by
      rw [p5y_level_succ, e1]
    rw [show i + 1 - 1 = i by omega, e2, e1]
    exact p5y_L_mid S m hμ hint h p w hh hp hw y _ _
  have hb' : ∀ y, ∀ i i', 1 ≤ i' → i' ≤ i → dd i' y ≤ dd i y :=
    fun y => p5y_diff_mono (fun i => dd i y) (hb y)
  -- (c) nonnegative at zero inventory
  have hc : ∀ i, 1 ≤ i → 0 ≤ dd i 0 := by
    intro i hi
    have h1 : 0 ≤ dd 1 0 := by simp only [hdd, hL]; simpa using sub_nonneg.2 h0
    exact h1.trans (hb' 0 i 1 le_rfl hi)
  -- (d) Lipschitz in the inventory
  have hd : ∀ i y y', |dd i y - dd i y'| ≤ 2 * w * |y - y'| := by
    intro i y y'
    have k1 := p5y_L_lip_x S m hμ h p w hw y y' (countLevel s Δ K i)
    have k2 := p5y_L_lip_x S m hμ h p w hw y y' (countLevel s Δ K (i - 1))
    simp only [hdd, hL]
    have e : onHandScore S m h p w y (countLevel s Δ K i) -
        onHandScore S m h p w y (countLevel s Δ K (i - 1)) -
        (onHandScore S m h p w y' (countLevel s Δ K i) -
          onHandScore S m h p w y' (countLevel s Δ K (i - 1))) =
        (onHandScore S m h p w y (countLevel s Δ K i) -
          onHandScore S m h p w y' (countLevel s Δ K i)) -
        (onHandScore S m h p w y (countLevel s Δ K (i - 1)) -
          onHandScore S m h p w y' (countLevel s Δ K (i - 1))) := by ring
    rw [e]
    calc _ ≤ |onHandScore S m h p w y (countLevel s Δ K i) -
          onHandScore S m h p w y' (countLevel s Δ K i)| +
        |onHandScore S m h p w y (countLevel s Δ K (i - 1)) -
          onHandScore S m h p w y' (countLevel s Δ K (i - 1))| := abs_sub _ _
      _ ≤ w * |y - y'| + w * |y - y'| := add_le_add k1 k2
      _ = 2 * w * |y - y'| := by ring
  -- the counted set
  set P : ℕ → Prop := fun i => ∃ y ∈ Set.Ico 0 x, L y (countLevel s Δ K i) <
    L y (countLevel s Δ K (i - 1)) with hP
  have hPd : ∀ i, P i ↔ ∃ y ∈ Set.Ico 0 x, dd i y < 0 := by
    intro i; simp only [hP, hdd, sub_neg]
  have hclosed : ∀ i i', P i → 1 ≤ i' → i' ≤ i → P i' := by
    intro i i' hPi hi' hii
    rw [hPd] at hPi ⊢
    obtain ⟨y, hy, hlt⟩ := hPi
    exact ⟨y, hy, lt_of_le_of_lt (hb' y i i' hi' hii) hlt⟩
  set J := (Finset.Icc 1 (K - 1)).filter P with hJ
  have hrule : countRule S m h p w s Δ K x = countLevel s Δ K J.card := by
    simp only [countRule, hJ, hP, hL]
  have hjK : J.card ≤ K - 1 := p5y_card_le P K
  -- (i) the first `card J` steps lower the score
  have hlow : ∀ i, 1 ≤ i → i ≤ J.card → P i := by
    intro i hi1 hij
    by_contra hnot
    have hsub : J ⊆ Finset.Icc 1 (i - 1) := by
      intro i'' hi''
      rw [hJ, Finset.mem_filter, Finset.mem_Icc] at hi''
      rw [Finset.mem_Icc]
      refine ⟨hi''.1.1, ?_⟩
      by_contra hge
      exact hnot (hclosed i'' i hi''.2 hi1 (by omega))
    have := Finset.card_le_card hsub
    rw [Nat.card_Icc] at this
    omega
  -- (ii) the later steps do not
  have hhigh : ∀ i, J.card < i → i ≤ K - 1 → ¬ P i := by
    intro i hji hiK hPi
    have hsub : Finset.Icc 1 i ⊆ J := by
      intro i' hi'
      rw [Finset.mem_Icc] at hi'
      rw [hJ, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hi'.1, by omega⟩, hclosed i i' hPi hi'.1 hi'.2⟩
    have := Finset.card_le_card hsub
    rw [Nat.card_Icc] at this
    omega
  rw [hrule]
  refine p5y_seq_min (fun i => L x (countLevel s Δ K i)) J.card (K - 1) hjK ?_ ?_ k hk
  · intro i hi1 hij
    obtain ⟨y, hy, hlt⟩ := (hPd i).1 (hlow i hi1 hij)
    have := ha i hi1 y x hy.2.le
    simp only [hdd] at this hlt
    linarith
  · intro i hji hiK
    have hnot := hhigh i hji hiK
    rw [hPd] at hnot
    push Not at hnot
    have hge : 0 ≤ dd i x := by
      rcases hx.lt_or_eq with hxp | hx0
      · refine le_of_forall_pos_le_add (fun ε hε => ?_)
        set δ := min (x / 2) (ε / (2 * w + 1)) with hδ
        have hδ0 : 0 < δ := lt_min (by linarith) (by positivity)
        have hδx : δ ≤ x / 2 := min_le_left _ _
        have hδε : δ ≤ ε / (2 * w + 1) := min_le_right _ _
        have h1 := hnot (x - δ) ⟨by linarith, by linarith⟩
        have h2 := hd i x (x - δ)
        rw [show x - (x - δ) = δ by ring, abs_of_pos hδ0] at h2
        have h3 : 2 * w * δ ≤ ε := by
          have : δ * (2 * w + 1) ≤ ε := by rwa [le_div_iff₀ (by positivity)] at hδε
          nlinarith
        have h4 := neg_abs_le (dd i x - dd i (x - δ))
        linarith
      · rw [← hx0]; exact hc i (by omega)
    simp only [hdd] at hge
    linarith

/-- The argmin rule picks a minimizer of the score over `[s, z]`. -/
lemma p5y_argmin_spec {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (S : DemandEnv μ) (m : ℕ) (h p w s z : ℝ) (hh : 0 ≤ h)
    (hp : 0 ≤ p) (hw : 0 ≤ w) (hsz : s ≤ z) (x : ℝ) :
    argminRule S m h p w s z x ∈ Set.Icc s z ∧
      ∀ r' ∈ Set.Icc s z, onHandScore S m h p w x (argminRule S m h p w s z x) ≤
        onHandScore S m h p w x r' := by
  have hcont := p5y_L_cont_r S m hμ hint h p w hh hp hw x
  set A := {r : ℝ | r ∈ Set.Icc s z ∧
    ∀ r' ∈ Set.Icc s z, onHandScore S m h p w x r ≤ onHandScore S m h p w x r'} with hA
  have hne : A.Nonempty := by
    obtain ⟨r, hr, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 hsz)
      hcont.continuousOn
    exact ⟨r, hr, fun r' hr' => hmin hr'⟩
  have hAeq : A = Set.Icc s z ∩ ⋂ r' ∈ Set.Icc s z,
      {r | onHandScore S m h p w x r ≤ onHandScore S m h p w x r'} := by
    ext r; simp [hA]
  have hcl : IsClosed A := by
    rw [hAeq]
    exact isClosed_Icc.inter (isClosed_biInter (fun r' _ => isClosed_le hcont continuous_const))
  have hbdd : BddBelow A := ⟨s, fun r hr => hr.1.1⟩
  exact hcl.csInf_mem hne hbdd

/-- The argmin rule is nondecreasing in the on-hand inventory. -/
lemma p5y_argmin_mono {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (S : DemandEnv μ) (m : ℕ) (h p w s z : ℝ) (hh : 0 ≤ h)
    (hp : 0 ≤ p) (hw : 0 ≤ w) (hsz : s ≤ z) : Monotone (argminRule S m h p w s z) := by
  intro x x' hx
  obtain ⟨ha1, ha2⟩ := p5y_argmin_spec hμ hint S m h p w s z hh hp hw hsz x
  obtain ⟨hb1, hb2⟩ := p5y_argmin_spec hμ hint S m h p w s z hh hp hw hsz x'
  set a := argminRule S m h p w s z x
  set a' := argminRule S m h p w s z x'
  by_contra hlt
  push Not at hlt
  have hnotmem : ¬ (∀ r' ∈ Set.Icc s z, onHandScore S m h p w x a' ≤
      onHandScore S m h p w x r') := by
    intro hall
    have : a ≤ a' := csInf_le ⟨s, fun r hr => hr.1.1⟩ ⟨hb1, hall⟩
    linarith
  push Not at hnotmem
  obtain ⟨r'', hr'', hlt''⟩ := hnotmem
  have h1 := ha2 r'' hr''
  have h2 := p5y_L_dd S m hμ h p w hw x x' a a' hx hlt.le
  have h3 := hb2 a ha1
  linarith

/-- The saving `γ(x) = L_x(s) - L_x(rule x)` of a rule that minimizes the score over a menu
containing `s` and lying above `s` is nonnegative and nondecreasing. -/
lemma p5y_gamma {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (S : DemandEnv μ) (m : ℕ) (h p w s : ℝ) (hw : 0 ≤ w) (Menu : Set ℝ) (hsM : s ∈ Menu)
    (hMs : ∀ r ∈ Menu, s ≤ r) (rule : ℝ → ℝ)
    (hrule : ∀ x, 0 ≤ x → rule x ∈ Menu ∧
      ∀ r ∈ Menu, onHandScore S m h p w x (rule x) ≤ onHandScore S m h p w x r) :
    (∀ x, 0 ≤ x → 0 ≤ onHandScore S m h p w x s - onHandScore S m h p w x (rule x)) ∧
      MonotoneOn (fun x => onHandScore S m h p w x s - onHandScore S m h p w x (rule x))
        (Set.Ici 0) := by
  refine ⟨fun x hx => sub_nonneg.2 ((hrule x hx).2 s hsM), fun x hx x' hx' hxx => ?_⟩
  simp only
  have h1 := p5y_L_dd S m hμ h p w hw x x' (rule x) s hxx (hMs _ (hrule x hx).1)
  have h2 := (hrule x' hx').2 (rule x) (hrule x hx).1
  linarith

/-! ## E. The density bound and the drop of the score -/

lemma p5y_int_pos (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ) (c : ℝ) :
    Integrable (fun t : ℝ => max 0 (c - t)) μ := by
  have := ((integrable_const c).sub hint).pos_part
  refine this.congr (Eventually.of_forall fun y => ?_)
  simp [max_comm]

lemma p5y_I_step (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ)
    (b δ : ℝ) (hδ : 0 ≤ δ) :
    ∫ t, max 0 (b + δ - t) ∂μ - ∫ t, max 0 (b - t) ∂μ ≤ δ * (μ (Set.Iic (b + δ))).toReal := by
  rw [← integral_sub (p5y_int_pos μ hint _) (p5y_int_pos μ hint _)]
  have hI : Integrable ((Set.Iic (b + δ)).indicator (fun _ => δ)) μ :=
    (integrable_const _).indicator measurableSet_Iic
  calc ∫ t, (max 0 (b + δ - t) - max 0 (b - t)) ∂μ
        ≤ ∫ t, (Set.Iic (b + δ)).indicator (fun _ => δ) t ∂μ := by
          refine integral_mono ((p5y_int_pos μ hint _).sub (p5y_int_pos μ hint _)) hI
            (fun t => ?_)
          by_cases ht : t ≤ b + δ
          · rw [Set.indicator_of_mem (show t ∈ Set.Iic (b + δ) from ht)]
            simp only [max_def]; split_ifs <;> linarith
          · rw [Set.indicator_of_notMem (show t ∉ Set.Iic (b + δ) from ht)]
            push Not at ht
            rw [max_eq_left (by linarith), max_eq_left (by linarith)]; simp
    _ = δ * (μ (Set.Iic (b + δ))).toReal := by
          rw [integral_indicator_const _ measurableSet_Iic, smul_eq_mul, measureReal_def,
            mul_comm]

lemma p5y_sum_lin (N : ℕ) (δ c M : ℝ) :
    ∑ j ∈ Finset.range N, δ * (c + M * (((j : ℝ) + 1) * δ)) =
      N * δ * c + M * δ ^ 2 * ((N : ℝ) * (N + 1) / 2) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- The density bound: `E(a + v - D)⁺ - E(a - D)⁺ ≤ v F(a) + M v² / 2`. -/
lemma p5y_I_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ) (M : ℝ)
    (hM : ∀ a b : ℝ, a ≤ b → (μ (Set.Ioc a b)).toReal ≤ M * (b - a)) (a v : ℝ) (hv : 0 ≤ v) :
    ∫ t, max 0 (a + v - t) ∂μ - ∫ t, max 0 (a - t) ∂μ ≤
      v * (μ (Set.Iic a)).toReal + M * v ^ 2 / 2 := by
  set I := fun c => ∫ t, max 0 (c - t) ∂μ with hI
  have hM0 := (p5y_M_pos μ M hM).le
  have key : ∀ N : ℕ, 1 ≤ N → I (a + v) - I a ≤
      v * (μ (Set.Iic a)).toReal + M * v ^ 2 / 2 + M * v ^ 2 / (2 * N) := by
    intro N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    set δ := v / N with hδdef
    have hδ : 0 ≤ δ := div_nonneg hv hNpos.le
    have hNδ : (N : ℝ) * δ = v := by rw [hδdef]; field_simp
    have htel : I (a + v) - I a = ∑ j ∈ Finset.range N,
        (I (a + ((j : ℝ) + 1) * δ) - I (a + (j : ℝ) * δ)) := by
      have := Finset.sum_range_sub (fun j : ℕ => I (a + (j : ℝ) * δ)) N
      simp only [Nat.cast_add, Nat.cast_one] at this
      rw [this, hNδ]
      simp
    have hterm : ∀ j ∈ Finset.range N, I (a + ((j : ℝ) + 1) * δ) - I (a + (j : ℝ) * δ) ≤
        δ * ((μ (Set.Iic a)).toReal + M * (((j : ℝ) + 1) * δ)) := by
      intro j _
      have h1 := p5y_I_step μ hint (a + (j : ℝ) * δ) δ hδ
      have e : a + (j : ℝ) * δ + δ = a + ((j : ℝ) + 1) * δ := by ring
      rw [e] at h1
      have hj0 : (0 : ℝ) ≤ ((j : ℝ) + 1) * δ := by positivity
      have h2 := p5y_F_lip μ M hM a (a + ((j : ℝ) + 1) * δ) (by linarith)
      rw [show a + ((j : ℝ) + 1) * δ - a = ((j : ℝ) + 1) * δ by ring] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 hδ
      exact h1.trans h3
    rw [htel]
    refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
    rw [p5y_sum_lin, hNδ, hδdef]
    field_simp
    ring
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  obtain ⟨N, hN⟩ := exists_nat_gt (M * v ^ 2 / (2 * ε))
  have h1 := key (N + 1) (by omega)
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have h2 : M * v ^ 2 / (2 * ((N + 1 : ℕ) : ℝ)) ≤ ε := by
    push_cast
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hN
    nlinarith
  linarith

/-- `g(s) - g(s + v) ≥ v (p - (p + h) F(s)) - (p + h) M v² / 2`. -/
lemma p5y_g_drop (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ) (M : ℝ)
    (hM : ∀ a b : ℝ, a ≤ b → (μ (Set.Ioc a b)).toReal ≤ M * (b - a)) (h p : ℝ) (hh : 0 ≤ h)
    (hp : 0 ≤ p) (s v : ℝ) (hv : 0 ≤ v) :
    v * (p - (p + h) * (μ (Set.Iic s)).toReal) - (p + h) * M * v ^ 2 / 2 ≤
      mismatch μ h p s - mismatch μ h p (s + v) := by
  have hid : mismatch μ h p s - mismatch μ h p (s + v) =
      (h + p) * (∫ t, max 0 (s - t) ∂μ - ∫ t, max 0 (s + v - t) ∂μ) + p * v := by
    unfold mismatch
    rw [← integral_sub (p5y_int_mis μ hint h p s) (p5y_int_mis μ hint h p (s + v))]
    have e : ∀ x : ℝ, (h * max 0 (s - x) + p * max 0 (x - s)) -
        (h * max 0 (s + v - x) + p * max 0 (x - (s + v))) =
        (h + p) * (max 0 (s - x) - max 0 (s + v - x)) + p * v := by
      intro x
      have k : ∀ c : ℝ, max 0 (x - c) = max 0 (c - x) + (x - c) := by
        intro c; simp only [max_def]; split_ifs <;> linarith
      rw [k s, k (s + v)]; ring
    refine (integral_congr_ae (Eventually.of_forall e)).trans ?_
    have i1 : Integrable (fun t => (h + p) * (max 0 (s - t) - max 0 (s + v - t))) μ :=
      ((p5y_int_pos μ hint s).sub (p5y_int_pos μ hint (s + v))).const_mul (h + p)
    rw [integral_add i1 (integrable_const (p * v)), integral_const_mul,
      integral_sub (p5y_int_pos μ hint s) (p5y_int_pos μ hint (s + v)), integral_const,
      probReal_univ, one_smul]
  rw [hid]
  have := p5y_I_bound μ hint M hM s v hv
  have hhp : 0 ≤ h + p := by linarith
  nlinarith

lemma p5y_phi_mono (v c c' : ℝ) (hv : 0 ≤ v) (hc : c ≤ c') :
    max 0 (c + v) - max 0 c ≤ max 0 (c' + v) - max 0 c' := by
  simp only [max_def]; split_ifs <;> linarith

/-- `E[1{G}·f(D_t)] = P(G)·E f(D)` for `𝓕_t`-measurable `G` (from `shelf_life_lower_bound`). -/
lemma p5y_peel {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) (t : ℕ) (G : S.Ω → ℝ)
    (hG : Measurable[S.𝓕 t] G) (f : ℝ → ℝ) (hf : Measurable f) :
    ∫ ω, G ω * f (S.D t ω) ∂S.P = (∫ ω, G ω ∂S.P) * ∫ x, f x ∂μ := by
  have hGm : Measurable G := hG.mono (S.𝓕.le t) le_rfl
  have hfD : Measurable (fun ω => f (S.D t ω)) := hf.comp (p5y_D_meas S t)
  have hfDc : Measurable[MeasurableSpace.comap (S.D t) inferInstance] (fun ω => f (S.D t ω)) :=
    hf.comp (comap_measurable (S.D t))
  have hind : IndepFun G (fun ω => f (S.D t ω)) S.P := by
    have h1 : Indep (MeasurableSpace.comap (fun ω => f (S.D t ω)) inferInstance)
        (MeasurableSpace.comap G inferInstance) S.P :=
      indep_of_indep_of_le_right (indep_of_indep_of_le_left (S.indep t) hfDc.comap_le)
        hG.comap_le
    exact ((IndepFun_iff_Indep _ _ _).2 h1).symm
  rw [hind.integral_fun_mul_eq_mul_integral hGm.aestronglyMeasurable hfD.aestronglyMeasurable]
  congr 1
  have h2 := integral_map (μ := S.P) (p5y_D_meas S t).aemeasurable
    (hf.aestronglyMeasurable (μ := S.P.map (S.D t)))
  rw [S.law t] at h2
  exact h2.symm

/-- The expiry part of the score drop at `x = (s - y)⁺`. -/
lemma p5y_T_term {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (S : DemandEnv μ) (m : ℕ) (_hm : 2 ≤ m) (s v y z : ℝ) (hv : 0 ≤ v)
    (hsvz : s + v ≤ z) :
    ∫ ω, max 0 (s + v - (S.D (m - 1) ω + max (max 0 (s - y))
        (∑ j ∈ Finset.range (m - 1), S.D j ω))) ∂S.P
      - ∫ ω, max 0 (s - (S.D (m - 1) ω + max (max 0 (s - y))
        (∑ j ∈ Finset.range (m - 1), S.D j ω))) ∂S.P
      ≤ (S.P {ω | ∑ j ∈ Finset.range (m - 1), S.D j ω ≤ z}).toReal *
        (∫ t, max 0 (y + v - t) ∂μ - ∫ t, max 0 (y - t) ∂μ) := by
  set x := max 0 (s - y) with hx
  set Z' : S.Ω → ℝ := fun ω => ∑ j ∈ Finset.range (m - 1), S.D j ω with hZ'
  have hZ'F : Measurable[S.𝓕 (m - 1)] Z' := by
    refine Finset.measurable_sum _ (fun j hj => ?_)
    rw [Finset.mem_range] at hj
    exact (S.meas j).mono (S.𝓕.mono (by omega)) le_rfl
  set G : S.Ω → ℝ := fun ω => if Z' ω ≤ z then (1 : ℝ) else 0 with hG
  have hGF : Measurable[S.𝓕 (m - 1)] G :=
    Measurable.ite (measurableSet_le hZ'F measurable_const) measurable_const measurable_const
  have hGm : Measurable G := hGF.mono (S.𝓕.le _) le_rfl
  set ψ : ℝ → ℝ := fun t => max 0 (y + v - t) - max 0 (y - t) with hψ
  have hψm : Measurable ψ := by
    simp only [hψ]
    exact (measurable_const.max (measurable_const.sub measurable_id)).sub
      (measurable_const.max (measurable_const.sub measurable_id))
  have hψb : ∀ t, |ψ t| ≤ v := by
    intro t
    simp only [hψ]
    have := p5y_max0_lip (y + v - t) (y - t)
    rw [show y + v - t - (y - t) = v by ring, abs_of_nonneg hv] at this
    exact this
  have hRint : Integrable (fun ω => G ω * ψ (S.D (m - 1) ω)) S.P := by
    refine Integrable.of_bound (C := v)
      ((hGm.mul (hψm.comp (p5y_D_meas S _))).aestronglyMeasurable) (ae_of_all _ (fun ω => ?_))
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |G ω| ≤ 1 := by simp only [hG]; split_ifs <;> norm_num
    calc |G ω| * |ψ (S.D (m - 1) ω)| ≤ 1 * v :=
          mul_le_mul h1 (hψb _) (abs_nonneg _) zero_le_one
      _ = v := one_mul v
  rw [← integral_sub (p5y_int S m hμ x (s + v)) (p5y_int S m hμ x s)]
  calc _ ≤ ∫ ω, G ω * ψ (S.D (m - 1) ω) ∂S.P := by
        refine integral_mono_ae ((p5y_int S m hμ x (s + v)).sub (p5y_int S m hμ x s)) hRint ?_
        filter_upwards [p5y_demand_nonneg hμ S] with ω hω
        have hZ0 : 0 ≤ Z' ω := Finset.sum_nonneg (fun j _ => hω j)
        simp only [hG]
        split_ifs with hz
        · rw [one_mul]
          simp only [hψ]
          have hc : s - (S.D (m - 1) ω + max x (Z' ω)) ≤ y - S.D (m - 1) ω := by
            have h1 := le_max_left x (Z' ω)
            have h2 : s - y ≤ x := le_max_right 0 (s - y)
            linarith
          have := p5y_phi_mono v _ _ hv hc
          rw [show s - (S.D (m - 1) ω + max x (Z' ω)) + v =
            s + v - (S.D (m - 1) ω + max x (Z' ω)) by ring,
            show y - S.D (m - 1) ω + v = y + v - S.D (m - 1) ω by ring] at this
          exact this
        · rw [zero_mul]
          push Not at hz
          have h1 := le_max_right x (Z' ω)
          have h2 := hω (m - 1)
          rw [max_eq_left (by linarith), max_eq_left (by linarith)]
          simp
    _ = (∫ ω, G ω ∂S.P) * ∫ t, ψ t ∂μ := p5y_peel S (m - 1) G hGF ψ hψm
    _ = _ := by
        congr 1
        · have e1 : G = Set.indicator {ω | Z' ω ≤ z} 1 := by
            funext ω; simp [hG, Set.indicator_apply]
          rw [e1, integral_indicator_one (measurableSet_le (hZ'F.mono (S.𝓕.le _) le_rfl)
            measurable_const), measureReal_def]
        · simp only [hψ]
          exact integral_sub (p5y_int_pos μ hint _) (p5y_int_pos μ hint _)

/-- The drop of the score from `s` to `s + v` at `x = (s - y)⁺` (Step 4). -/
lemma p5y_score_drop {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (M : ℝ)
    (hM : ∀ a b : ℝ, a ≤ b → (μ (Set.Ioc a b)).toReal ≤ M * (b - a))
    (S : DemandEnv μ) (m : ℕ) (hm : 2 ≤ m) (h p w : ℝ) (hh : 0 ≤ h) (hp : 0 ≤ p)
    (hw : 0 ≤ w) (s v y z : ℝ) (hv : 0 ≤ v) (hsvz : s + v ≤ z) :
    v * (p - (p + h) * (μ (Set.Iic s)).toReal -
        w * (S.P {ω | ∑ j ∈ Finset.range (m - 1), S.D j ω ≤ z}).toReal *
          (μ (Set.Iic y)).toReal)
      - (p + h + w * (S.P {ω | ∑ j ∈ Finset.range (m - 1), S.D j ω ≤ z}).toReal) * M * v ^ 2 / 2
      ≤ onHandScore S m h p w (max 0 (s - y)) s - onHandScore S m h p w (max 0 (s - y)) (s + v) := by
  unfold onHandScore
  have hg := p5y_g_drop μ hint M hM h p hh hp s v hv
  have hT := p5y_T_term hμ hint S m hm s v y z hv hsvz
  have hI := p5y_I_bound μ hint M hM y v hv
  set P := (S.P {ω | ∑ j ∈ Finset.range (m - 1), S.D j ω ≤ z}).toReal
  have hP : 0 ≤ P := ENNReal.toReal_nonneg
  have hwP : 0 ≤ w * P := mul_nonneg hw hP
  have h1 := mul_le_mul_of_nonneg_left hT hw
  have h2 := mul_le_mul_of_nonneg_left hI hwP
  nlinarith

/-! ## E2. `F(D)` is uniform on `[0, 1]`, and the grid integral -/

lemma p5y_law_F (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0) (M : ℝ)
    (hM : ∀ a b : ℝ, a ≤ b → (μ (Set.Ioc a b)).toReal ≤ M * (b - a)) :
    μ.map (fun y => (μ (Set.Iic y)).toReal) = volume.restrict (Set.Icc (0 : ℝ) 1) := by
  set F : ℝ → ℝ := fun y => (μ (Set.Iic y)).toReal with hF
  have hFc : Continuous F := p5y_F_cont μ M hM
  have hFm : Measurable F := hFc.measurable
  have hF0 : ∀ y, 0 ≤ F y := fun y => ENNReal.toReal_nonneg
  have hF1 : ∀ y, F y ≤ 1 := fun y => by
    have := ENNReal.toReal_mono (measure_ne_top μ Set.univ)
      (measure_mono (Set.subset_univ (Set.Iic y)))
    simpa using this
  refine Measure.ext_of_Iic _ _ (fun a => ?_)
  rw [Measure.map_apply hFm measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
  rcases lt_or_ge a 0 with ha | ha
  · have e1 : F ⁻¹' Set.Iic a = ∅ := by
      ext y
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
      linarith [hF0 y]
    have e2 : Set.Iic a ∩ Set.Icc (0 : ℝ) 1 = ∅ := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro h1 h2; linarith
    rw [e1, e2]; simp
  rcases le_or_gt 1 a with ha1 | ha1
  · have e1 : F ⁻¹' Set.Iic a = Set.univ := by
      ext y
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true]
      linarith [hF1 y]
    have e2 : Set.Iic a ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 1 := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
      constructor
      · intro h; exact h.2
      · intro h; exact ⟨by linarith [h.2], h⟩
    rw [e1, e2, Real.volume_Icc]; simp
  set T := {y | F y ≤ a} with hT
  have hTne : T.Nonempty := ⟨-1, by
    show F (-1) ≤ a
    simp only [hF]
    rw [p5y_F_neg μ hμ (-1) (by norm_num)]; exact ha⟩
  have hTbdd : BddAbove T := by
    obtain ⟨y0, hy0⟩ : ∃ y0, a < F y0 := by
      obtain ⟨y0, hy0⟩ := ((tendsto_cdf_atTop μ).eventually (lt_mem_nhds ha1)).exists
      refine ⟨y0, ?_⟩
      simp only [hF]
      rw [← measureReal_def, ← cdf_eq_real]; exact hy0
    refine ⟨y0, fun y hy => ?_⟩
    by_contra hcon
    push Not at hcon
    have h1 := p5y_F_mono μ y0 y hcon.le
    have h2 : F y ≤ a := hy
    simp only [hF] at h2 hy0
    linarith
  have hTcl : IsClosed T := isClosed_le hFc continuous_const
  set q := sSup T with hq
  have hqT : q ∈ T := hTcl.csSup_mem hTne hTbdd
  have hFq : F q = a := by
    refine le_antisymm hqT ?_
    refine le_of_forall_pos_le_add (fun ε hε => ?_)
    have hM0 := p5y_M_pos μ M hM
    have hδ : 0 < ε / (M + 1) := by positivity
    have h1 : q + ε / (M + 1) ∉ T := fun hm => by
      have := le_csSup hTbdd hm; linarith
    have h2 : a < F (q + ε / (M + 1)) := by
      by_contra hc; push Not at hc; exact h1 hc
    have h3 := p5y_F_lip μ M hM q (q + ε / (M + 1)) (by linarith)
    have h4 : M * (q + ε / (M + 1) - q) ≤ ε := by
      rw [add_sub_cancel_left, mul_div_assoc', div_le_iff₀ (by linarith)]
      nlinarith
    simp only [hF] at h2 ⊢
    linarith
  have e1 : F ⁻¹' Set.Iic a = Set.Iic q := by
    ext y
    simp only [Set.mem_preimage, Set.mem_Iic]
    constructor
    · intro hy; exact le_csSup hTbdd hy
    · intro hy; rw [← hFq]; exact p5y_F_mono μ y q hy
  have e2 : Set.Iic a ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 a := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    constructor
    · intro h; exact ⟨h.2.1, h.1⟩
    · intro h; exact ⟨h.2, h.1, by linarith [h.2]⟩
  rw [e1, e2, Real.volume_Icc, sub_zero, ← hFq]
  exact (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm

lemma p5y_int_F (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0) (M : ℝ)
    (hM : ∀ a b : ℝ, a ≤ b → (μ (Set.Ioc a b)).toReal ≤ M * (b - a)) (φ : ℝ → ℝ)
    (hφ : Continuous φ) :
    Integrable (fun y => φ ((μ (Set.Iic y)).toReal)) μ ∧
      ∫ y, φ ((μ (Set.Iic y)).toReal) ∂μ = ∫ u in (0 : ℝ)..1, φ u := by
  have hFm := (p5y_F_cont μ M hM).measurable
  have hlaw := p5y_law_F μ hμ M hM
  have hint : Integrable φ (volume.restrict (Set.Icc (0 : ℝ) 1)) := hφ.integrableOn_Icc
  constructor
  · have : Integrable φ (μ.map (fun y => (μ (Set.Iic y)).toReal)) := by rw [hlaw]; exact hint
    exact this.comp_measurable hFm
  · rw [← integral_map hFm.aemeasurable hφ.aestronglyMeasurable, hlaw,
      intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]

lemma p5y_sum_sq (K : ℕ) :
    ∑ j ∈ Finset.range K, ((j : ℝ)) ^ 2 = ((K : ℝ) - 1) * K * (2 * K - 1) / 6 := by
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma p5y_int_lin (a c d : ℝ) :
    ∫ ξ in c..d, (2 * a * ξ - a ^ 2) = a * (d ^ 2 - c ^ 2) - a ^ 2 * (d - c) := by
  have i1 : IntervalIntegrable (fun ξ : ℝ => 2 * a * ξ) volume c d :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun _ : ℝ => a ^ 2) volume c d :=
    continuous_const.intervalIntegrable _ _
  rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul, integral_id,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- The grid integral: the mean of `max_j (ξ² - (ξ - a_j)²)` over `ξ ∈ [0, 1]` is at least
`1/3 - 1/(3 (2K - 1)²)`. -/
lemma p5y_cell_int (K : ℕ) (hK : 1 ≤ K) (B : ℝ → ℝ) (hB : Continuous B)
    (hBj : ∀ j < K, ∀ ξ, 2 * (2 * (j : ℝ) / (2 * K - 1)) * ξ - (2 * (j : ℝ) / (2 * K - 1)) ^ 2
      ≤ B ξ) :
    1 / 3 - 1 / (3 * (2 * (K : ℝ) - 1) ^ 2) ≤ ∫ ξ in (0 : ℝ)..1, B ξ := by
  set n : ℝ := 2 * (K : ℝ) - 1 with hn
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hn1 : 1 ≤ n := by linarith
  have hn0 : 0 < n := by linarith
  set c : ℕ → ℝ := fun j => if j = 0 then 0 else (2 * (j : ℝ) - 1) / n with hc
  have hc0 : c 0 = 0 := by simp [hc]
  have hcK : c K = 1 := by
    simp only [hc, if_neg (by omega : K ≠ 0)]
    rw [div_self hn0.ne']
  have hcmono : ∀ j, c j ≤ c (j + 1) := by
    intro j
    simp only [hc, if_neg (Nat.succ_ne_zero j)]
    split_ifs with hj
    · subst hj; simp; positivity
    · push_cast
      exact div_le_div_of_nonneg_right (by linarith) hn0.le
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals (f := B) (μ := volume) (a := c)
    (n := K) (fun k _ => hB.intervalIntegrable _ _)
  rw [hc0, hcK] at hsplit
  rw [← hsplit]
  have hterm : ∀ j ∈ Finset.range K, 8 * (j : ℝ) ^ 2 / n ^ 3 ≤ ∫ ξ in c j..c (j + 1), B ξ := by
    intro j hj
    rw [Finset.mem_range] at hj
    have h1 : ∫ ξ in c j..c (j + 1), (2 * (2 * (j : ℝ) / n) * ξ - (2 * (j : ℝ) / n) ^ 2) ≤
        ∫ ξ in c j..c (j + 1), B ξ :=
      intervalIntegral.integral_mono_on (hcmono j) (Continuous.intervalIntegrable (by fun_prop) _ _)
        (hB.intervalIntegrable _ _)
        (fun ξ _ => hBj j hj ξ)
    rw [p5y_int_lin] at h1
    refine le_trans (le_of_eq ?_) h1
    by_cases hj0 : j = 0
    · subst hj0; simp
    · simp only [hc, if_neg hj0, if_neg (Nat.succ_ne_zero j)]
      push_cast
      field_simp
      ring
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum hterm)
  rw [← Finset.sum_div, ← Finset.mul_sum, p5y_sum_sq]
  have hKn : (K : ℝ) = (n + 1) / 2 := by rw [hn]; ring
  rw [hKn]
  have hn0' : n ≠ 0 := hn0.ne'
  field_simp
  ring

/-- The expected gain over the grid (Step 4 for a menu of `K` targets). -/
lemma p5y_gain_int {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0) (M : ℝ)
    (hM : ∀ a b : ℝ, a ≤ b → (μ (Set.Ioc a b)).toReal ≤ M * (b - a)) (s β lam H : ℝ)
    (hβ : 0 < β) (hβl : β ≤ lam) (hH : 0 < H) (K : ℕ) (hK : 1 ≤ K)
    (γ : ℝ → ℝ) (hγ0 : ∀ x, 0 ≤ x → 0 ≤ γ x) (hγmono : MonotoneOn γ (Set.Ici 0))
    (hγj : ∀ y, ∀ j < K, β ^ 2 / (2 * H) * (2 * (2 * (j : ℝ) / (2 * K - 1)) *
        (1 - lam / β * (μ (Set.Iic y)).toReal) - (2 * (j : ℝ) / (2 * K - 1)) ^ 2) ≤
        γ (max 0 (s - y))) :
    (1 - 1 / (2 * (K : ℝ) - 1) ^ 2) * (β ^ 3 / (6 * lam * H)) ≤ ∫ y, γ (max 0 (s - y)) ∂μ := by
  have hlam : 0 < lam := lt_of_lt_of_le hβ hβl
  have hne : (Finset.range K).Nonempty := ⟨0, Finset.mem_range.2 (by omega)⟩
  set a : ℕ → ℝ := fun j => 2 * (j : ℝ) / (2 * K - 1) with ha
  set B : ℝ → ℝ := fun ξ => (Finset.range K).sup' hne (fun j => 2 * a j * ξ - a j ^ 2) with hB
  have hBc : Continuous B := Continuous.finset_sup'_apply hne (fun j _ => by fun_prop)
  have hBj : ∀ j < K, ∀ ξ, 2 * a j * ξ - a j ^ 2 ≤ B ξ := fun j hj ξ =>
    Finset.le_sup' (fun j => 2 * a j * ξ - a j ^ 2) (Finset.mem_range.2 hj)
  have hB0 : ∀ ξ, 0 ≤ B ξ := fun ξ => by
    have := hBj 0 (by omega) ξ
    simp only [ha, Nat.cast_zero, mul_zero, zero_div, zero_mul] at this
    simpa using this
  set φ : ℝ → ℝ := fun u => β ^ 2 / (2 * H) * B (1 - lam / β * u) with hφ
  have hφc : Continuous φ := by fun_prop
  have hφ0 : ∀ u, 0 ≤ φ u := fun u => mul_nonneg (by positivity) (hB0 _)
  obtain ⟨hφi, hφe⟩ := p5y_int_F μ hμ M hM φ hφc
  -- the gain dominates `φ(F(y))`
  have hpt : ∀ y, φ ((μ (Set.Iic y)).toReal) ≤ γ (max 0 (s - y)) := by
    intro y
    obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_sup' hne
      (fun j => 2 * a j * (1 - lam / β * (μ (Set.Iic y)).toReal) - a j ^ 2)
    simp only [hφ, hB]
    rw [hjeq]
    exact hγj y j (Finset.mem_range.1 hj)
  -- integrability of the gain
  have hγanti : Antitone (fun y => γ (max 0 (s - y))) := by
    intro y y' hyy
    exact hγmono (le_max_left 0 (s - y')) (le_max_left 0 (s - y))
      (max_le_max le_rfl (by linarith))
  have hae : ∀ᵐ y ∂μ, 0 ≤ y := by
    rw [ae_iff]
    have e : {a : ℝ | ¬ 0 ≤ a} = Set.Iio 0 := by ext; simp
    rw [e]; exact hμ
  have hγint : Integrable (fun y => γ (max 0 (s - y))) μ := by
    refine Integrable.of_bound hγanti.measurable.aestronglyMeasurable (γ (max 0 s)) ?_
    filter_upwards [hae] with y hy
    have h0 := hγ0 _ (le_max_left 0 (s - y))
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact hγmono (le_max_left 0 (s - y)) (le_max_left 0 s) (max_le_max le_rfl (by linarith))
  have h1 : ∫ y, φ ((μ (Set.Iic y)).toReal) ∂μ ≤ ∫ y, γ (max 0 (s - y)) ∂μ :=
    integral_mono hφi hγint hpt
  rw [hφe] at h1
  refine le_trans ?_ h1
  -- restrict to `[0, β / λ]` and substitute `ξ = 1 - (λ / β) u`
  have hb1 : β / lam ≤ 1 := by rw [div_le_one hlam]; exact hβl
  have hb0 : 0 ≤ β / lam := by positivity
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hφc.intervalIntegrable (μ := volume) 0 (β / lam))
    (hφc.intervalIntegrable (μ := volume) (β / lam) 1)
  rw [← hsplit]
  have hrest : 0 ≤ ∫ u in β / lam..1, φ u :=
    intervalIntegral.integral_nonneg hb1 (fun u _ => hφ0 u)
  have hsub : ∫ u in (0 : ℝ)..β / lam, φ u = β ^ 2 / (2 * H) * (β / lam * ∫ ξ in (0 : ℝ)..1, B ξ) := by
    simp only [hφ]
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have hc : lam / β ≠ 0 := by positivity
    rw [intervalIntegral.integral_comp_sub_mul (f := B) hc 1, smul_eq_mul, inv_div]
    congr 2
    · field_simp; ring
    · ring
  have hcell := p5y_cell_int K hK B hBc hBj
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hn0 : 0 < 2 * (K : ℝ) - 1 := by linarith
  have hfin : (1 - 1 / (2 * (K : ℝ) - 1) ^ 2) * (β ^ 3 / (6 * lam * H)) =
      β ^ 2 / (2 * H) * (β / lam * (1 / 3 - 1 / (3 * (2 * (K : ℝ) - 1) ^ 2))) := by
    field_simp
    ring
  rw [hfin, hsub]
  have hpos : 0 ≤ β ^ 2 / (2 * H) * (β / lam) := by positivity
  have := mul_le_mul_of_nonneg_left hcell hpos
  nlinarith

/-! ## F. When two targets strictly improve on one; the policy of an on-hand rule -/

lemma p5y_demand_ge {μ : Measure ℝ} (c : ℝ) (hc : μ (Set.Iio c) = 0) (S : DemandEnv μ) :
    ∀ᵐ ω ∂S.P, ∀ t, c ≤ S.D t ω := by
  rw [ae_all_iff]
  intro t
  have h1 : S.P (S.D t ⁻¹' Set.Iio c) = 0 := by
    have := Measure.map_apply (μ := S.P) (p5y_D_meas S t) (measurableSet_Iio (a := c))
    rw [S.law t, hc] at this
    exact this.symm
  rw [ae_iff]
  have hset : {ω | ¬ c ≤ S.D t ω} = S.D t ⁻¹' Set.Iio c := by
    ext ω; simp
  rw [hset]; exact h1

/-- If every window surplus is a.s. nonpositive at `σ`, then `W(σ) = 0`. -/
lemma p5y_W_zero {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (S : DemandEnv μ) (σ : ℝ) (hσ : 0 ≤ σ)
    (hsur : ∀ᵐ ω ∂S.P, ∀ i, σ ≤ ∑ j ∈ Finset.range m, S.D (i + j) ω) :
    p5yW S m σ = 0 := by
  have hl := (p5y_W_spec hμ hint m hm 1 1 0 one_pos one_pos le_rfl S σ hσ).1
  have h0 : ∀ n : ℕ, (∫ ω, packing m n (fun k => S.D k ω) (fun _ => σ) ∂S.P) / n = 0 := by
    intro n
    have : ∫ ω, packing m n (fun k => S.D k ω) (fun _ => σ) ∂S.P = 0 := by
      have e : (fun ω => packing m n (fun k => S.D k ω) (fun _ => σ)) =ᵐ[S.P] fun _ => 0 := by
        filter_upwards [hsur] with ω hω
        refine le_antisymm (p5y_pk_nonpos m hm _ _ (fun i => ?_) n) (p5y_pk_nonneg m hm _ _ n)
        simp only [windowSurplus]
        linarith [hω i]
      rw [integral_congr_ae e]; simp
    rw [this, zero_div]
  simp only [h0] at hl
  exact tendsto_nhds_unique hl tendsto_const_nhds

lemma p5y_W0 {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (S : DemandEnv μ) : p5yW S m 0 = 0 := by
  refine p5y_W_zero hμ hint m hm S 0 le_rfl ?_
  filter_upwards [p5y_demand_nonneg hμ S] with ω hω i
  exact Finset.sum_nonneg (fun j _ => hω (i + j))

/-- `β = 0` (the best constant target is `z`) forces `w W(z) = 0`. -/
lemma p5y_wW_zero {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (M : ℝ)
    (hM : ∀ a b : ℝ, a ≤ b → (μ (Set.Ioc a b)).toReal ≤ M * (b - a))
    (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p) (hw : 0 ≤ w)
    (S : DemandEnv μ)
    (hbest : avgCost S m h p w (fun _ _ => nvTarget μ h p) = menuCost μ m h p w 1) :
    w * p5yW S m (nvTarget μ h p) = 0 := by
  set z := nvTarget μ h p with hz
  have hz0 : 0 < z := p5y_z_pos μ hμ M hM h p hh hp
  have hz0' : z ≠ 0 := hz0.ne'
  have hM0 := p5y_M_pos μ M hM
  have hW0 := p5y_W0 hμ hint m hm S
  have hWnn := p5y_W_nonneg hμ hint m hm S z hz0.le
  have hcvx := (expiry_rate_shape μ hμ hint m hm S (p5yW S m)
    (fun σ hσ => (p5y_W_spec hμ hint m hm h p w hh hp hw S σ hσ).1)).2.1
  have hFz : (μ (Set.Iic z)).toReal = p / (p + h) := p5y_F_z μ hμ M hM h p hh hp
  have key : ∀ ε, 0 < ε → ε ≤ z → w * p5yW S m z ≤ (p + h) * M * z * ε := by
    intro ε hε hεz
    have hopt := p5y_opt_real hμ hint m hm h p w hh hp hw S z hz0.le hbest (z - ε) (by linarith)
    have hg := p5y_g_right μ hint h p hh.le hp.le (z - ε) z (by linarith)
    have hF := p5y_F_lip μ M hM (z - ε) z (by linarith)
    rw [hFz, show z - (z - ε) = ε by ring] at hF
    -- convexity between `0` and `z`
    have hc := hcvx.2 (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hz0.le)
      (by positivity : (0 : ℝ) ≤ ε / z) (by rw [sub_nonneg, div_le_one hz0]; exact hεz :
        (0 : ℝ) ≤ 1 - ε / z) (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, hW0] at hc
    have e : (1 - ε / z) * z = z - ε := by field_simp
    rw [e] at hc
    -- `w (W(z) - W(z - ε)) ≤ (p + h) M ε²`
    have h1 : w * (p5yW S m z - p5yW S m (z - ε)) ≤ (p + h) * M * ε ^ 2 := by
      have h2 : mismatch μ h p (z - ε) - mismatch μ h p z ≤
          ε * (p - (p + h) * (μ (Set.Iic (z - ε))).toReal) := by nlinarith
      have h3 : p - (p + h) * (μ (Set.Iic (z - ε))).toReal ≤ (p + h) * M * ε := by
        have : p = (p + h) * (p / (p + h)) := by field_simp
        nlinarith
      nlinarith
    have h4 : ε / z * p5yW S m z ≤ p5yW S m z - p5yW S m (z - ε) := by nlinarith
    have h5 := mul_le_mul_of_nonneg_left h4 hw
    have h6 : w * (ε / z * p5yW S m z) = ε / z * (w * p5yW S m z) := by ring
    rw [h6] at h5
    have h7 : ε / z * (w * p5yW S m z) ≤ (p + h) * M * ε ^ 2 := h5.trans h1
    rw [div_mul_eq_mul_div, div_le_iff₀ hz0] at h7
    nlinarith
  have hle : w * p5yW S m z ≤ 0 := by
    refine le_of_forall_pos_le_add (fun δ hδ => ?_)
    set ε := min z (δ / ((p + h) * M * z + 1)) with hε
    have hε0 : 0 < ε := lt_min hz0 (by positivity)
    have hεz : ε ≤ z := min_le_left _ _
    have hεδ : ε ≤ δ / ((p + h) * M * z + 1) := min_le_right _ _
    have h1 := key ε hε0 hεz
    have h2 : (p + h) * M * z * ε ≤ δ := by
      rw [le_div_iff₀ (by positivity)] at hεδ
      have : 0 ≤ (p + h) * M * z := by positivity
      nlinarith
    linarith
  exact le_antisymm hle (mul_nonneg hw hWnn)

/-- Packing over `k` consecutive disjoint windows. -/
lemma p5y_pk_blocks (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (σ : ℝ) : ∀ k : ℕ,
    ∑ i ∈ Finset.range k, max 0 (σ - ∑ j ∈ Finset.range m, d (i * m + j)) ≤
      packing m (k * m) d (fun _ => σ) := by
  intro k
  induction k with
  | zero => simp [p5y_pk_nonneg m hm]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have pr := (packing_recursion m hm d).2.1 (fun _ => σ) ((k + 1) * m) (by nlinarith)
    rw [show (k + 1) * m - m = k * m by rw [add_mul, one_mul, Nat.add_sub_cancel]] at pr
    have hmono := p5y_pk_mono_n m hm d (fun _ => σ) (k * m) ((k + 1) * m - 1)
      (by rw [add_mul, one_mul]; omega)
    rw [pr]
    simp only [windowSurplus]
    rcases le_total 0 (σ - ∑ j ∈ Finset.range m, d (k * m + j)) with hpos | hneg
    · rw [max_eq_right hpos]
      exact le_max_of_le_right (by linarith)
    · rw [max_eq_left hneg]
      exact le_max_of_le_left (by linarith)

/-- If daily demand can fall below `z / m`, the fixed target `z` has a positive expiry rate. -/
lemma p5y_W_pos {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (S : DemandEnv μ) (z : ℝ) (hz : 0 ≤ z)
    (hpos : 0 < μ (Set.Iio (z / m))) : 0 < p5yW S m z := by
  set f : S.Ω → ℝ := fun ω => max 0 (z - ∑ j ∈ Finset.range m, S.D j ω) with hf
  have hZm : ∀ i, Measurable (fun ω => ∑ j ∈ Finset.range m, S.D (i + j) ω) := fun i =>
    Finset.measurable_sum _ (fun j _ => p5y_D_meas S _)
  have hfm : Measurable f := measurable_const.max (measurable_const.sub
    (Finset.measurable_sum _ (fun j _ => p5y_D_meas S j)))
  have hfi : ∀ i, Integrable (fun ω => max 0 (z - ∑ j ∈ Finset.range m, S.D (i + j) ω)) S.P :=
    fun i => by
      have hmm : Measurable (fun ω => max 0 (z - ∑ j ∈ Finset.range m, S.D (i + j) ω)) :=
        measurable_const.max (measurable_const.sub (hZm i))
      refine Integrable.of_bound hmm.aestronglyMeasurable (max 0 z) ?_
      filter_upwards [p5y_demand_nonneg hμ S] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      exact max_le_max le_rfl (by linarith [Finset.sum_nonneg (fun j (_ : j ∈ Finset.range m) =>
        hω (i + j))])
  -- every window has the law of the first
  have heq : ∀ i, ∫ ω, max 0 (z - ∑ j ∈ Finset.range m, S.D (i + j) ω) ∂S.P = ∫ ω, f ω ∂S.P := by
    intro i
    have hg : Measurable (fun x : Fin m → ℝ => max 0 (z - ∑ j, x j)) :=
      measurable_const.max (measurable_const.sub
        (Finset.measurable_sum _ (fun j _ => measurable_pi_apply j)))
    have key : ∀ k, ∫ ω, max 0 (z - ∑ j ∈ Finset.range m, S.D (k + j) ω) ∂S.P =
        ∫ x, max 0 (z - ∑ j, x j) ∂(Measure.pi (fun _ : Fin m => μ)) := by
      intro k
      have hV : Measurable (fun ω (j : Fin m) => S.D (k + j) ω) :=
        measurable_pi_lambda _ (fun j => p5y_D_meas S _)
      rw [← p5y_law_block S k m, integral_map hV.aemeasurable hg.aestronglyMeasurable]
      congr 1
      funext ω
      rw [Fin.sum_univ_eq_sum_range (fun j => S.D (k + j) ω) m]
    rw [key i]
    have := key 0
    simp only [zero_add] at this
    rw [this]
  -- the mean surplus of one window is positive
  have hc : 0 < ∫ ω, f ω ∂S.P := by
    have hfi0 : Integrable f S.P := by
      have := hfi 0
      simp only [zero_add] at this
      exact this
    have hf0 : 0 ≤ f := fun ω => by simp only [hf, Pi.zero_apply]; exact le_max_left _ _
    rw [integral_pos_iff_support_of_nonneg hf0 hfi0]
    have hbox := (p5y_box S.P μ (fun n => S.𝓕 n) (fun a b hab => S.𝓕.mono hab) S.D S.meas
      (fun n => S.𝓕.le n) S.indep S.law (fun _ => Set.Iio (z / m))
      (fun _ => measurableSet_Iio) m).2
    simp only [Finset.prod_const, Finset.card_range] at hbox
    have hsub : {ω | ∀ i < m, S.D i ω ∈ Set.Iio (z / m)} ⊆ Function.support f := by
      intro ω hω
      simp only [Set.mem_Iio] at hω
      rw [Function.mem_support]
      have hlt : ∑ j ∈ Finset.range m, S.D j ω < z := by
        calc ∑ j ∈ Finset.range m, S.D j ω < ∑ j ∈ Finset.range m, z / m :=
              Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.2 (by omega)⟩
                (fun j hj => hω j (Finset.mem_range.1 hj))
          _ = z := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              field_simp
      simp only [hf]
      rw [max_eq_right (by linarith)]
      linarith
    have hpow : 0 < μ (Set.Iio (z / m)) ^ m := ENNReal.pow_pos hpos m
    rw [← hbox] at hpow
    exact lt_of_lt_of_le hpow (measure_mono hsub)
  -- pass to the limit along `n = k m`
  have hl := (p5y_W_spec hμ hint m hm 1 1 0 one_pos one_pos le_rfl S z hz).1
  have hkm : Tendsto (fun k : ℕ => k * m) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun a b hab => Nat.mul_le_mul_right m hab)
      (fun b => ⟨b, Nat.le_mul_of_pos_right b (by omega)⟩)
  have hl2 := hl.comp hkm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hlow : (∫ ω, f ω ∂S.P) / m ≤ p5yW S m z := by
    refine ge_of_tendsto hl2 ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    simp only [Function.comp]
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have h1 : (k : ℝ) * ∫ ω, f ω ∂S.P ≤ ∫ ω, packing m (k * m) (fun i => S.D i ω) (fun _ => z) ∂S.P := by
      have h2 : ∫ ω, ∑ i ∈ Finset.range k, max 0 (z - ∑ j ∈ Finset.range m, S.D (i * m + j) ω)
          ∂S.P ≤ ∫ ω, packing m (k * m) (fun i => S.D i ω) (fun _ => z) ∂S.P :=
        integral_mono (integrable_finsetSum _ (fun i _ => hfi (i * m)))
          (p5y_int_packing S hμ m hm _ z) (fun ω => p5y_pk_blocks m hm (fun i => S.D i ω) z k)
      rw [integral_finsetSum _ (fun i _ => hfi (i * m))] at h2
      simp only [heq, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
      exact h2
    push_cast
    rw [div_le_div_iff₀ hm0 (by positivity)]
    nlinarith
  exact lt_of_lt_of_le (div_pos hc hm0) hlow

/-- If daily demand never falls below `z / m`, the fixed target `z` never expires. -/
lemma p5y_W_none {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (S : DemandEnv μ) (z : ℝ) (hz : 0 ≤ z)
    (hnone : μ (Set.Iio (z / m)) = 0) : p5yW S m z = 0 := by
  refine p5y_W_zero hμ hint m hm S z hz ?_
  filter_upwards [p5y_demand_ge (z / m) hnone S] with ω hω i
  calc z = ∑ j ∈ Finset.range m, z / m := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
        field_simp
    _ ≤ ∑ j ∈ Finset.range m, S.D (i + j) ω := Finset.sum_le_sum (fun j _ => hω (i + j))

/-- `q_reset = P(D_1 + ⋯ + D_{m-1} ≥ z) > 0`. -/
lemma p5y_q_pos {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0) (M : ℝ)
    (hM : ∀ a b : ℝ, a ≤ b → (μ (Set.Ioc a b)).toReal ≤ M * (b - a))
    (m : ℕ) (hm : 2 ≤ m) (h p : ℝ) (hh : 0 < h) (hp : 0 < p) (S : DemandEnv μ) :
    0 < (S.P {ω | nvTarget μ h p ≤ ∑ j ∈ Finset.range (m - 1), S.D j ω}).toReal := by
  set z := nvTarget μ h p
  have hFz := p5y_F_z μ hμ M hM h p hh hp
  have hlt1 : μ (Set.Iic z) < 1 := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), hFz, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by rw [div_lt_one (by linarith)]; linarith)
  have hIci : 0 < μ (Set.Ici z) := by
    have e : Set.Ici z = (Set.Iio z)ᶜ := by ext; simp
    rw [e, prob_compl_eq_one_sub measurableSet_Iio]
    have : μ (Set.Iio z) < 1 := lt_of_le_of_lt (measure_mono Set.Iio_subset_Iic_self) hlt1
    exact tsub_pos_of_lt this
  have hD0 : S.P {ω | z ≤ S.D 0 ω} = μ (Set.Ici z) := by
    have := Measure.map_apply (μ := S.P) (p5y_D_meas S 0) (measurableSet_Ici (a := z))
    rw [S.law 0] at this
    exact this.symm
  have hsub : S.P {ω | z ≤ S.D 0 ω} ≤
      S.P {ω | z ≤ ∑ j ∈ Finset.range (m - 1), S.D j ω} := by
    refine measure_mono_ae ?_
    filter_upwards [p5y_demand_nonneg hμ S] with ω hω
    intro (h1 : z ≤ S.D 0 ω)
    show z ≤ ∑ j ∈ Finset.range (m - 1), S.D j ω
    have := Finset.single_le_sum (f := fun j => S.D j ω) (fun j _ => hω j)
      (Finset.mem_range.2 (show 0 < m - 1 by omega))
    linarith
  rw [hD0] at hsub
  exact ENNReal.toReal_pos (lt_of_lt_of_le hIci hsub).ne' (measure_ne_top _ _)

/-! ### The policy of an on-hand rule -/

lemma p5y_postOrder_meas (m k : ℕ) :
    Measurable (fun z : (ℕ → ℝ) × ℝ => postOrder m z.1 z.2 k) := by
  unfold postOrder
  by_cases hk : k = m - 1
  · simp only [if_pos hk]
    exact ((measurable_pi_apply k).comp measurable_fst).add (measurable_const.max
      (measurable_snd.sub (Finset.measurable_sum _
        (fun j _ => (measurable_pi_apply j).comp measurable_fst))))
  · simp only [if_neg hk]
    exact (measurable_pi_apply k).comp measurable_fst

lemma p5y_leftover_meas (k : ℕ) :
    Measurable (fun z : (ℕ → ℝ) × ℝ => leftover z.1 z.2 k) := by
  unfold leftover
  exact ((measurable_pi_apply k).comp measurable_fst).min (measurable_const.max
    ((Finset.measurable_sum _ (fun j _ => (measurable_pi_apply j).comp measurable_fst)).sub
      measurable_snd))

lemma p5y_age_meas (m : ℕ) :
    Measurable (fun z : (ℕ → ℝ) × ℝ × ℝ => ageStock m (postOrder m z.1 z.2.1) z.2.2) := by
  have hpo : Measurable (fun z : (ℕ → ℝ) × ℝ × ℝ => postOrder m z.1 z.2.1) :=
    measurable_pi_lambda _ (fun j => (p5y_postOrder_meas m j).comp
      (measurable_fst.prodMk measurable_snd.fst))
  refine measurable_pi_lambda _ (fun k => ?_)
  simp only [ageStock]
  split_ifs
  · exact (p5y_leftover_meas (k + 1)).comp (hpo.prodMk measurable_snd.snd)
  · exact measurable_const

lemma p5y_state_meas {μ : Measure ℝ} (S : DemandEnv μ) (m : ℕ) (rule : ℝ → ℝ)
    (hr : Measurable rule) (t : ℕ) :
    Measurable[S.𝓕 t] (fun ω => onHandState m rule (fun i => S.D i ω) t) := by
  induction t with
  | zero => simp only [onHandState]; exact measurable_const
  | succ t ih =>
    simp only [onHandState]
    have h1 : Measurable[S.𝓕 (t + 1)] (fun ω => onHandState m rule (fun i => S.D i ω) t) :=
      ih.mono (S.𝓕.mono (Nat.le_succ t)) le_rfl
    have h2 : Measurable[S.𝓕 (t + 1)] (fun ω => rule (∑ k ∈ Finset.range m,
        onHandState m rule (fun i => S.D i ω) t k)) :=
      hr.comp (Finset.measurable_sum _ (fun k _ => (measurable_pi_apply k).comp h1))
    exact (p5y_age_meas m).comp (h1.prodMk (h2.prodMk (S.meas t)))

/-- The targets of an on-hand rule form an admissible policy. -/
noncomputable def p5yPol {μ : Measure ℝ} (S : DemandEnv μ) (m : ℕ) (rule : ℝ → ℝ)
    (hr : Measurable rule) : Policy S :=
  ⟨fun t ω => onHandTarget m rule (fun i => S.D i ω) t, fun t =>
    hr.comp (Finset.measurable_sum _ (fun k _ =>
      (measurable_pi_apply k).comp (p5y_state_meas S m rule hr t)))⟩

lemma p5y_opt_le {μ : Measure ℝ} (S : DemandEnv μ) (m : ℕ) (h p w : ℝ) (rule : ℝ → ℝ)
    (hr : Measurable rule) :
    optCost μ m h p w ≤
      avgCost S m h p w (fun t ω => onHandTarget m rule (fun i => S.D i ω) t) :=
  iInf₂_le (f := fun (S' : DemandEnv μ) (π : Policy S') => avgCost S' m h p w π.y) S
    (p5yPol S m rule hr)

lemma p5y_opt_le_const {μ : Measure ℝ} (S : DemandEnv μ) (m : ℕ) (h p w c : ℝ) :
    optCost μ m h p w ≤ avgCost S m h p w (fun _ _ => c) :=
  iInf₂_le (f := fun (S' : DemandEnv μ) (π : Policy S') => avgCost S' m h p w π.y) S
    ⟨fun _ _ => c, fun _ => measurable_const⟩

/-! ## G. Assembly -/

lemma p5y_countRule_eq {μ : Measure ℝ} (S : DemandEnv μ) (m : ℕ) (h p w s Δ : ℝ) (K : ℕ)
    (x : ℝ) : ∃ j, j ≤ K - 1 ∧ countLevel s Δ K j = countRule S m h p w s Δ K x := by
  unfold countRule
  classical
  exact ⟨_, p5y_card_le _ K, rfl⟩


/-- `c G ≤ q I` from the bound `c β³ / (6 λ H) ≤ I` in the case `λ, β > 0`. -/
lemma p5y_G_le (q β lam H G I c : ℝ) (hq0 : 0 ≤ q) (hβ0 : 0 ≤ β)
    (hG : G = if 0 < lam then q * β ^ 3 / (6 * lam * H) else 0) (hI0 : 0 ≤ I)
    (hbound : 0 < lam → 0 < β → c * (β ^ 3 / (6 * lam * H)) ≤ I) : c * G ≤ q * I := by
  by_cases hlpos : 0 < lam
  · rw [if_pos hlpos] at hG
    rcases hβ0.lt_or_eq with hβpos | hβz
    · rw [hG]
      calc c * (q * β ^ 3 / (6 * lam * H)) = q * (c * (β ^ 3 / (6 * lam * H))) := by ring
        _ ≤ q * I := mul_le_mul_of_nonneg_left (hbound hlpos hβpos) hq0
    · rw [hG, ← hβz]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div]
      exact mul_nonneg hq0 hI0
  · rw [if_neg hlpos] at hG
    rw [hG, mul_zero]
    exact mul_nonneg hq0 hI0

/-- Basic facts about `β`, `λ`, `H`, `Δ`. -/
lemma p5y_basic (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (M : ℝ)
    (hM : ∀ a b : ℝ, a ≤ b → (μ (Set.Ioc a b)).toReal ≤ M * (b - a))
    (m : ℕ) (hm : 2 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p) (hw : 0 ≤ w)
    (S : DemandEnv μ) (sStar : ℝ) (hs : sStar ∈ Set.Icc 0 (nvTarget μ h p))
    (hbest : avgCost S m h p w (fun _ _ => sStar) = menuCost μ m h p w 1)
    (β lam H Δ : ℝ)
    (hβ : β = p - (p + h) * (μ (Set.Iic sStar)).toReal)
    (hlam : lam = w * (S.P {ω | ∑ j ∈ Finset.range (m - 1), S.D j ω ≤ nvTarget μ h p}).toReal)
    (hH : H = (p + h + lam) * M) (hΔ : Δ = β / H) :
    0 ≤ β ∧ β ≤ lam ∧ 0 < H ∧ 0 ≤ Δ ∧ sStar + Δ ≤ nvTarget μ h p ∧
      β ≤ w * (S.P {ω | ∑ j ∈ Finset.range m, S.D j ω ≤ sStar}).toReal ∧
      (β = 0 → sStar = nvTarget μ h p) := by
  have hm1 : 1 ≤ m := by omega
  set z := nvTarget μ h p with hz
  have hs0 : 0 ≤ sStar := hs.1
  have hsz : sStar ≤ z := hs.2
  have hM0 : 0 < M := p5y_M_pos μ M hM
  have hFz : (μ (Set.Iic z)).toReal = p / (p + h) := p5y_F_z μ hμ M hM h p hh hp
  have hpe : p = (p + h) * (p / (p + h)) := by field_simp
  have hβ0 : 0 ≤ β := by
    rw [hβ]
    have := p5y_F_mono μ sStar z hsz
    rw [hFz] at this
    nlinarith
  have hβw : β ≤ w * (S.P {ω | ∑ j ∈ Finset.range m, S.D j ω ≤ sStar}).toReal := by
    rw [hβ]; exact p5y_beta_bound hμ hint M hM m hm1 h p w hh hp hw S sStar hs0 hbest
  have hβl : β ≤ lam := by
    rw [hlam]; exact hβw.trans (p5y_wP_le_lam hμ m hm1 w hw S sStar z hsz)
  have hlam0 : 0 ≤ lam := hβ0.trans hβl
  have hH0 : 0 < H := by
    rw [hH]
    have : 0 < p + h + lam := by linarith
    positivity
  have hΔ0 : 0 ≤ Δ := by rw [hΔ]; positivity
  have hβle : β ≤ (p + h) * M * (z - sStar) := by
    rw [hβ]
    have := p5y_F_lip μ M hM sStar z hsz
    rw [hFz] at this
    nlinarith
  have hΔz : sStar + Δ ≤ z := by
    have : Δ ≤ z - sStar := by
      rw [hΔ, div_le_iff₀ hH0, hH]
      have h1 : 0 ≤ M * (z - sStar) := mul_nonneg hM0.le (by linarith)
      nlinarith
    linarith
  refine ⟨hβ0, hβl, hH0, hΔ0, hΔz, hβw, fun hb => ?_⟩
  by_contra hne
  have hlt : sStar < z := lt_of_le_of_ne hsz hne
  have h1 := p5y_F_lt μ hμ h p hh hp sStar hlt
  have : 0 < p - (p + h) * (μ (Set.Iic sStar)).toReal := by nlinarith
  linarith [hβ]

/-- The score drop at the grid points. -/
lemma p5y_drop_grid (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (M : ℝ)
    (hM : ∀ a b : ℝ, a ≤ b → (μ (Set.Ioc a b)).toReal ≤ M * (b - a))
    (m : ℕ) (hm : 2 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p) (hw : 0 ≤ w)
    (S : DemandEnv μ) (sStar : ℝ) (hs : sStar ∈ Set.Icc 0 (nvTarget μ h p))
    (hbest : avgCost S m h p w (fun _ _ => sStar) = menuCost μ m h p w 1)
    (β lam H Δ : ℝ)
    (hβ : β = p - (p + h) * (μ (Set.Iic sStar)).toReal)
    (hlam : lam = w * (S.P {ω | ∑ j ∈ Finset.range (m - 1), S.D j ω ≤ nvTarget μ h p}).toReal)
    (hH : H = (p + h + lam) * M) (hΔ : Δ = β / H) (K : ℕ) (hK : 1 ≤ K) (j : ℕ) (hj : j < K) (y : ℝ) (hβpos : 0 < β) :
    β ^ 2 / (2 * H) * (2 * (2 * (j : ℝ) / (2 * K - 1)) *
        (1 - lam / β * (μ (Set.Iic y)).toReal) - (2 * (j : ℝ) / (2 * K - 1)) ^ 2) ≤
      onHandScore S m h p w (max 0 (sStar - y)) sStar -
        onHandScore S m h p w (max 0 (sStar - y)) (countLevel sStar Δ K j) := by
  obtain ⟨hβ0, hβl, hH0, hΔ0, hΔz, -, -⟩ := p5y_basic μ hμ hint M hM m hm h p w hh hp hw S sStar hs hbest β lam H Δ hβ hlam hH hΔ
  have hmem := p5y_level_mem sStar Δ hΔ0 K hK j (by omega)
  have hlev : countLevel sStar Δ K j = sStar + 2 * (j : ℝ) * Δ / (2 * K - 1) := by
    unfold countLevel; ring
  rw [hlev] at hmem ⊢
  have hv0 : 0 ≤ 2 * (j : ℝ) * Δ / (2 * K - 1) := by linarith [hmem.1]
  have hd := p5y_score_drop hμ hint M hM S m hm h p w hh.le hp.le hw sStar
    (2 * (j : ℝ) * Δ / (2 * K - 1)) y (nvTarget μ h p) hv0 (by linarith [hmem.2])
  rw [← hβ, ← hlam, ← hH] at hd
  refine le_trans (le_of_eq ?_) hd
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hn : (2 * (K : ℝ) - 1) ≠ 0 := by linarith
  have hH' : H ≠ 0 := hH0.ne'
  have hβ' : β ≠ 0 := hβpos.ne'
  rw [hΔ]
  field_simp

/-- Part (2): the count rules. -/
lemma p5y_part_count (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (M : ℝ)
    (hM : ∀ a b : ℝ, a ≤ b → (μ (Set.Ioc a b)).toReal ≤ M * (b - a))
    (m : ℕ) (hm : 2 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p) (hw : 0 ≤ w)
    (S : DemandEnv μ) (sStar : ℝ) (hs : sStar ∈ Set.Icc 0 (nvTarget μ h p))
    (hbest : avgCost S m h p w (fun _ _ => sStar) = menuCost μ m h p w 1)
    (β lam H Δ G : ℝ)
    (hβ : β = p - (p + h) * (μ (Set.Iic sStar)).toReal)
    (hlam : lam = w * (S.P {ω | ∑ j ∈ Finset.range (m - 1), S.D j ω ≤ nvTarget μ h p}).toReal)
    (hH : H = (p + h + lam) * M) (hΔ : Δ = β / H)
    (hG : G = if 0 < lam then
      (S.P {ω | nvTarget μ h p ≤ ∑ j ∈ Finset.range (m - 1), S.D j ω}).toReal * β ^ 3 /
        (6 * lam * H) else 0) (K : ℕ) (hK : 1 ≤ K) :
    avgCost S m h p w (fun t ω => onHandTarget m
        (countRule S m h p w sStar Δ K) (fun i => S.D i ω) t)
      + ENNReal.ofReal ((1 - 1 / (2 * (K : ℝ) - 1) ^ 2) * G) ≤ menuCost μ m h p w 1 := by
  have hm1 : 1 ≤ m := by omega
  obtain ⟨hβ0, hβl, hH0, hΔ0, hΔz, hβw, -⟩ := p5y_basic μ hμ hint M hM m hm h p w hh hp hw S sStar hs hbest β lam H Δ hβ hlam hH hΔ
  set z := nvTarget μ h p with hz
  set rule := countRule S m h p w sStar Δ K with hrule_def
  have hrm : Measurable rule := (p5y_countRule_mono S m h p w sStar Δ hΔ0 K hK).measurable
  have hrule : ∀ x, 0 ≤ x → rule x ∈ Set.Icc sStar z := fun x _ => by
    have := p5y_countRule_mem S m h p w sStar Δ hΔ0 K hK x
    exact ⟨this.1, this.2.trans hΔz⟩
  set Menu := (fun j => countLevel sStar Δ K j) '' {j | j ≤ K - 1} with hMenu
  have he0 : countLevel sStar Δ K 0 = sStar := by simp [countLevel]
  have hsM : sStar ∈ Menu := ⟨0, Nat.zero_le _, he0⟩
  have hMs : ∀ r ∈ Menu, sStar ≤ r := by
    rintro r ⟨j, hj, rfl⟩; exact (p5y_level_mem sStar Δ hΔ0 K hK j hj).1
  have h0 : onHandScore S m h p w 0 (countLevel sStar Δ K 0) ≤
      onHandScore S m h p w 0 (countLevel sStar Δ K 1) := by
    rw [he0]
    have h1le : sStar ≤ countLevel sStar Δ K 1 := by
      have := p5y_level_mono sStar Δ hΔ0 K hK (Nat.zero_le 1)
      rwa [he0] at this
    have := p5y_L0_sub S m hμ hint hm1 h p w hh.le hp.le hw sStar _ h1le
    have hnn : 0 ≤ (p + h) * (μ (Set.Iic sStar)).toReal - p +
        w * (S.P {ω | ∑ j ∈ Finset.range m, S.D j ω ≤ sStar}).toReal := by linarith
    nlinarith [mul_nonneg (sub_nonneg.2 h1le) hnn]
  have hruleM : ∀ x, 0 ≤ x → rule x ∈ Menu ∧
      ∀ r ∈ Menu, onHandScore S m h p w x (rule x) ≤ onHandScore S m h p w x r := by
    intro x hx
    refine ⟨?_, ?_⟩
    · obtain ⟨j, hj, hjeq⟩ := p5y_countRule_eq S m h p w sStar Δ K x
      exact ⟨j, hj, hjeq⟩
    · rintro r ⟨j, hj, rfl⟩
      exact p5y_countRule_min hμ hint S m h p w sStar Δ hh.le hp.le hw K h0 x hx j hj hΔ0 hK
  obtain ⟨hγ0, hγmono⟩ := p5y_gamma hμ S m h p w sStar hw Menu hsM hMs rule hruleM
  have hsav := onhand_rule_savings μ hμ hint m hm h p w hh hp hw S sStar hs rule hrm hrule
    (fun x => onHandScore S m h p w x sStar - onHandScore S m h p w x (rule x)) hγ0 hγmono
    (fun x _ => le_rfl)
  rw [hbest] at hsav
  refine le_trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)) hsav
  refine p5y_G_le _ β lam H G _ _ ENNReal.toReal_nonneg hβ0 (by rw [hG])
    (integral_nonneg (fun y => hγ0 _ (le_max_left _ _))) (fun hlpos hβpos => ?_)
  refine p5y_gain_int hμ M hM sStar β lam H hβpos hβl hH0 K hK _ hγ0 hγmono
    (fun y j hj => ?_)
  refine (p5y_drop_grid μ hμ hint M hM m hm h p w hh hp hw S sStar hs hbest β lam H Δ hβ hlam hH hΔ K hK j hj y hβpos).trans ?_
  have := (hruleM (max 0 (sStar - y)) (le_max_left _ _)).2 (countLevel sStar Δ K j)
    ⟨j, show j ≤ K - 1 by omega, rfl⟩
  linarith

/-- Part (1): the argmin rule. -/
lemma p5y_part_argmin (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (M : ℝ)
    (hM : ∀ a b : ℝ, a ≤ b → (μ (Set.Ioc a b)).toReal ≤ M * (b - a))
    (m : ℕ) (hm : 2 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p) (hw : 0 ≤ w)
    (S : DemandEnv μ) (sStar : ℝ) (hs : sStar ∈ Set.Icc 0 (nvTarget μ h p))
    (hbest : avgCost S m h p w (fun _ _ => sStar) = menuCost μ m h p w 1)
    (β lam H Δ G : ℝ)
    (hβ : β = p - (p + h) * (μ (Set.Iic sStar)).toReal)
    (hlam : lam = w * (S.P {ω | ∑ j ∈ Finset.range (m - 1), S.D j ω ≤ nvTarget μ h p}).toReal)
    (hH : H = (p + h + lam) * M) (hΔ : Δ = β / H)
    (hG : G = if 0 < lam then
      (S.P {ω | nvTarget μ h p ≤ ∑ j ∈ Finset.range (m - 1), S.D j ω}).toReal * β ^ 3 /
        (6 * lam * H) else 0) :
    avgCost S m h p w (fun t ω => onHandTarget m
        (argminRule S m h p w sStar (nvTarget μ h p)) (fun i => S.D i ω) t)
        + ENNReal.ofReal G ≤ menuCost μ m h p w 1 := by
  obtain ⟨hβ0, hβl, hH0, hΔ0, hΔz, -, -⟩ := p5y_basic μ hμ hint M hM m hm h p w hh hp hw S sStar hs hbest β lam H Δ hβ hlam hH hΔ
  set z := nvTarget μ h p with hz
  have hsz : sStar ≤ z := hs.2
  set rule := argminRule S m h p w sStar z with hrule_def
  have hrm : Measurable rule :=
    (p5y_argmin_mono hμ hint S m h p w sStar z hh.le hp.le hw hsz).measurable
  have hspec := p5y_argmin_spec hμ hint S m h p w sStar z hh.le hp.le hw hsz
  have hrule : ∀ x, 0 ≤ x → rule x ∈ Set.Icc sStar z := fun x _ => (hspec x).1
  obtain ⟨hγ0, hγmono⟩ := p5y_gamma hμ S m h p w sStar hw (Set.Icc sStar z) ⟨le_rfl, hsz⟩
    (fun r hr => hr.1) rule (fun x _ => hspec x)
  have hsav := onhand_rule_savings μ hμ hint m hm h p w hh hp hw S sStar hs rule hrm hrule
    (fun x => onHandScore S m h p w x sStar - onHandScore S m h p w x (rule x)) hγ0 hγmono
    (fun x _ => le_rfl)
  rw [hbest] at hsav
  refine le_trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)) hsav
  rw [← one_mul G]
  refine p5y_G_le _ β lam H G _ 1 ENNReal.toReal_nonneg hβ0 (by rw [hG])
    (integral_nonneg (fun y => hγ0 _ (le_max_left _ _))) (fun hlpos hβpos => ?_)
  rw [one_mul]
  have hKb : ∀ K : ℕ, 1 ≤ K → (1 - 1 / (2 * (K : ℝ) - 1) ^ 2) * (β ^ 3 / (6 * lam * H)) ≤
      ∫ y, (fun x => onHandScore S m h p w x sStar - onHandScore S m h p w x (rule x))
        (max 0 (sStar - y)) ∂μ := by
    intro K hK
    refine p5y_gain_int hμ M hM sStar β lam H hβpos hβl hH0 K hK _ hγ0 hγmono
      (fun y j hj => ?_)
    refine (p5y_drop_grid μ hμ hint M hM m hm h p w hh hp hw S sStar hs hbest β lam H Δ hβ hlam hH hΔ K hK j hj y hβpos).trans ?_
    have hmem := p5y_level_mem sStar Δ hΔ0 K hK j (by omega)
    have := (hspec (max 0 (sStar - y))).2 (countLevel sStar Δ K j)
      ⟨hmem.1, hmem.2.trans hΔz⟩
    linarith
  set C := β ^ 3 / (6 * lam * H) with hC
  have hC0 : 0 ≤ C := div_nonneg (pow_nonneg hβ0 3) (mul_pos (mul_pos (by norm_num) hlpos) hH0).le
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  obtain ⟨N, hN⟩ := exists_nat_gt (C / ε)
  have h1 := hKb (N + 1) (by omega)
  push_cast at h1
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hsq : (N : ℝ) + 1 ≤ (2 * ((N : ℝ) + 1) - 1) ^ 2 := by nlinarith
  have hsq0 : 0 < (2 * ((N : ℝ) + 1) - 1) ^ 2 := by
    have : (0 : ℝ) < 2 * ((N : ℝ) + 1) - 1 := by linarith
    positivity
  have hCN : C < ε * ((N : ℝ) + 1) := by
    rw [div_lt_iff₀ hε] at hN
    nlinarith
  have h2 : 1 / (2 * ((N : ℝ) + 1) - 1) ^ 2 * C ≤ ε := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hsq0]
    nlinarith
  nlinarith

/-- Part (3), positivity of `G`. -/
lemma p5y_part_Gpos (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (M : ℝ)
    (hM : ∀ a b : ℝ, a ≤ b → (μ (Set.Ioc a b)).toReal ≤ M * (b - a))
    (m : ℕ) (hm : 2 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p) (hw : 0 ≤ w)
    (S : DemandEnv μ) (sStar : ℝ) (hs : sStar ∈ Set.Icc 0 (nvTarget μ h p))
    (hbest : avgCost S m h p w (fun _ _ => sStar) = menuCost μ m h p w 1)
    (β lam H Δ G : ℝ)
    (hβ : β = p - (p + h) * (μ (Set.Iic sStar)).toReal)
    (hlam : lam = w * (S.P {ω | ∑ j ∈ Finset.range (m - 1), S.D j ω ≤ nvTarget μ h p}).toReal)
    (hH : H = (p + h + lam) * M) (hΔ : Δ = β / H)
    (hG : G = if 0 < lam then
      (S.P {ω | nvTarget μ h p ≤ ∑ j ∈ Finset.range (m - 1), S.D j ω}).toReal * β ^ 3 /
        (6 * lam * H) else 0) (hwpos : 0 < w) (hpos : 0 < μ (Set.Iio (nvTarget μ h p / m))) :
    0 < G := by
  have hm1 : 1 ≤ m := by omega
  obtain ⟨hβ0, hβl, hH0, -, -, -, hβzero⟩ := p5y_basic μ hμ hint M hM m hm h p w hh hp hw S sStar hs hbest β lam H Δ hβ hlam hH hΔ
  have hz0 : 0 < nvTarget μ h p := p5y_z_pos μ hμ M hM h p hh hp
  have hβpos : 0 < β := by
    rcases hβ0.lt_or_eq with h1 | h1
    · exact h1
    · exfalso
      have hsz' := hβzero h1.symm
      rw [hsz'] at hbest
      have hwW := p5y_wW_zero hμ hint M hM m hm1 h p w hh hp hw S hbest
      have hWp := p5y_W_pos hμ hint m hm1 S (nvTarget μ h p) hz0.le hpos
      have := mul_pos hwpos hWp
      linarith
  have hlpos : 0 < lam := lt_of_lt_of_le hβpos hβl
  rw [hG, if_pos hlpos]
  have hqpos := p5y_q_pos hμ M hM m hm h p hh hp S
  positivity

/-- Part (3): two targets strictly improve on one exactly when `P(D < z/m) > 0`. -/
lemma p5y_part_strict (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (M : ℝ)
    (hM : ∀ a b : ℝ, a ≤ b → (μ (Set.Ioc a b)).toReal ≤ M * (b - a))
    (m : ℕ) (hm : 2 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p) (hw : 0 ≤ w)
    (S : DemandEnv μ) (sStar : ℝ) (hs : sStar ∈ Set.Icc 0 (nvTarget μ h p))
    (hbest : avgCost S m h p w (fun _ _ => sStar) = menuCost μ m h p w 1)
    (β lam H Δ G : ℝ)
    (hβ : β = p - (p + h) * (μ (Set.Iic sStar)).toReal)
    (hlam : lam = w * (S.P {ω | ∑ j ∈ Finset.range (m - 1), S.D j ω ≤ nvTarget μ h p}).toReal)
    (hH : H = (p + h + lam) * M) (hΔ : Δ = β / H)
    (hG : G = if 0 < lam then
      (S.P {ω | nvTarget μ h p ≤ ∑ j ∈ Finset.range (m - 1), S.D j ω}).toReal * β ^ 3 /
        (6 * lam * H) else 0) (hwpos : 0 < w) :
    avgCost S m h p w (fun t ω => onHandTarget m
        (countRule S m h p w sStar Δ 2) (fun i => S.D i ω) t) < menuCost μ m h p w 1 ↔
      0 < μ (Set.Iio (nvTarget μ h p / m)) := by
  have hm1 : 1 ≤ m := by omega
  obtain ⟨-, -, -, hΔ0, -, -, -⟩ := p5y_basic μ hμ hint M hM m hm h p w hh hp hw S sStar hs hbest β lam H Δ hβ hlam hH hΔ
  have hz0 : 0 < nvTarget μ h p := p5y_z_pos μ hμ M hM h p hh hp
  refine ⟨fun hlt => ?_, fun hpos => ?_⟩
  · by_contra hnot
    have hzero : μ (Set.Iio (nvTarget μ h p / m)) = 0 := by
      rw [pos_iff_ne_zero, not_not] at hnot; exact hnot
    have hW := p5y_W_none hμ hint m hm1 S (nvTarget μ h p) hz0.le hzero
    have h1 := p5y_menu_le_avg μ m h p w S (nvTarget μ h p)
    rw [(p5y_W_spec hμ hint m hm1 h p w hh hp hw S (nvTarget μ h p) hz0.le).2, hW, mul_zero,
      add_zero] at h1
    have h2 := newsvendor_lower_bound μ hμ hint m hm1 h p w hh hp hw
    have h3 := p5y_opt_le S m h p w (countRule S m h p w sStar Δ 2)
      (p5y_countRule_mono S m h p w sStar Δ hΔ0 2 (by norm_num)).measurable
    have h4 : menuCost μ m h p w 1 ≤ avgCost S m h p w (fun t ω => onHandTarget m
        (countRule S m h p w sStar Δ 2) (fun i => S.D i ω) t) := h1.trans (h2.trans h3)
    exact absurd hlt (not_lt.2 h4)
  · have hG2 := p5y_part_count μ hμ hint M hM m hm h p w hh hp hw S sStar hs hbest β lam H Δ G hβ hlam hH hΔ hG 2 (by norm_num)
    have hGp := p5y_part_Gpos μ hμ hint M hM m hm h p w hh hp hw S sStar hs hbest β lam H Δ G hβ hlam hH hΔ hG hwpos hpos
    have hc : 0 < (1 - 1 / (2 * ((2 : ℕ) : ℝ) - 1) ^ 2) * G := by
      have : (1 - 1 / (2 * ((2 : ℕ) : ℝ) - 1) ^ 2) = 8 / 9 := by norm_num
      rw [this]; positivity
    have hfin : menuCost μ m h p w 1 ≠ ⊤ := by
      rw [← hbest, (p5y_W_spec hμ hint m hm1 h p w hh hp hw S sStar hs.1).2]
      exact ENNReal.ofReal_ne_top
    have ha : avgCost S m h p w (fun t ω => onHandTarget m
        (countRule S m h p w sStar Δ 2) (fun i => S.D i ω) t) ≠ ⊤ :=
      ne_top_of_le_ne_top hfin (le_trans le_self_add hG2)
    exact lt_of_lt_of_le (ENNReal.lt_add_right ha (ENNReal.ofReal_pos.2 hc).ne') hG2

/-- Part (4): with `λ = 0` the newsvendor target is optimal. -/
lemma p5y_part_opt (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (M : ℝ)
    (hM : ∀ a b : ℝ, a ≤ b → (μ (Set.Ioc a b)).toReal ≤ M * (b - a))
    (m : ℕ) (hm : 2 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p) (hw : 0 ≤ w)
    (S : DemandEnv μ) (sStar : ℝ) (hs : sStar ∈ Set.Icc 0 (nvTarget μ h p))
    (hbest : avgCost S m h p w (fun _ _ => sStar) = menuCost μ m h p w 1)
    (β lam H Δ : ℝ)
    (hβ : β = p - (p + h) * (μ (Set.Iic sStar)).toReal)
    (hlam : lam = w * (S.P {ω | ∑ j ∈ Finset.range (m - 1), S.D j ω ≤ nvTarget μ h p}).toReal)
    (hH : H = (p + h + lam) * M) (hΔ : Δ = β / H) (hl0 : lam = 0) :
    avgCost S m h p w (fun _ _ => nvTarget μ h p) = optCost μ m h p w := by
  have hm1 : 1 ≤ m := by omega
  obtain ⟨hβ0, hβl, -, -, -, -, hβzero⟩ := p5y_basic μ hμ hint M hM m hm h p w hh hp hw S sStar hs hbest β lam H Δ hβ hlam hH hΔ
  have hz0 : 0 < nvTarget μ h p := p5y_z_pos μ hμ M hM h p hh hp
  have hβz : β = 0 := le_antisymm (hβl.trans hl0.le) hβ0
  have hsz' := hβzero hβz
  rw [hsz'] at hbest
  have hwW := p5y_wW_zero hμ hint M hM m hm1 h p w hh hp hw S hbest
  refine le_antisymm ?_ (p5y_opt_le_const S m h p w (nvTarget μ h p))
  rw [(p5y_W_spec hμ hint m hm1 h p w hh hp hw S (nvTarget μ h p) hz0.le).2, hwW, add_zero]
  exact newsvendor_lower_bound μ hμ hint m hm1 h p w hh hp hw

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (M : ℝ)
    (hM : ∀ a b : ℝ, a ≤ b → (μ (Set.Ioc a b)).toReal ≤ M * (b - a))
    (m : ℕ) (hm : 2 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p) (hw : 0 ≤ w)
    (S : DemandEnv μ) (sStar : ℝ) (hs : sStar ∈ Set.Icc 0 (nvTarget μ h p))
    (hbest : avgCost S m h p w (fun _ _ => sStar) = menuCost μ m h p w 1)
    (β lam H Δ G : ℝ)
    (hβ : β = p - (p + h) * (μ (Set.Iic sStar)).toReal)
    (hlam : lam = w * (S.P {ω | ∑ j ∈ Finset.range (m - 1), S.D j ω ≤ nvTarget μ h p}).toReal)
    (hH : H = (p + h + lam) * M) (hΔ : Δ = β / H)
    (hG : G = if 0 < lam then
      (S.P {ω | nvTarget μ h p ≤ ∑ j ∈ Finset.range (m - 1), S.D j ω}).toReal * β ^ 3 /
        (6 * lam * H) else 0) :
    avgCost S m h p w (fun t ω => onHandTarget m
        (argminRule S m h p w sStar (nvTarget μ h p)) (fun i => S.D i ω) t)
        + ENNReal.ofReal G ≤ menuCost μ m h p w 1 ∧
      (∀ K : ℕ, 1 ≤ K →
        avgCost S m h p w (fun t ω => onHandTarget m
            (countRule S m h p w sStar Δ K) (fun i => S.D i ω) t)
          + ENNReal.ofReal ((1 - 1 / (2 * (K : ℝ) - 1) ^ 2) * G) ≤ menuCost μ m h p w 1) ∧
      (0 < w →
        ((avgCost S m h p w (fun t ω => onHandTarget m
            (countRule S m h p w sStar Δ 2) (fun i => S.D i ω) t) < menuCost μ m h p w 1 ↔
          0 < μ (Set.Iio (nvTarget μ h p / m))) ∧
        (0 < μ (Set.Iio (nvTarget μ h p / m)) → 0 < G))) ∧
      (lam = 0 → avgCost S m h p w (fun _ _ => nvTarget μ h p) = optCost μ m h p w) :=
  ⟨p5y_part_argmin μ hμ hint M hM m hm h p w hh hp hw S sStar hs hbest β lam H Δ G hβ hlam hH hΔ hG, fun K hK => p5y_part_count μ hμ hint M hM m hm h p w hh hp hw S sStar hs hbest β lam H Δ G hβ hlam hH hΔ hG K hK,
    fun hwpos => ⟨p5y_part_strict μ hμ hint M hM m hm h p w hh hp hw S sStar hs hbest β lam H Δ G hβ hlam hH hΔ hG hwpos, p5y_part_Gpos μ hμ hint M hM m hm h p w hh hp hw S sStar hs hbest β lam H Δ G hβ hlam hH hΔ hG hwpos⟩,
    p5y_part_opt μ hμ hint M hM m hm h p w hh hp hw S sStar hs hbest β lam H Δ hβ hlam hH hΔ⟩
