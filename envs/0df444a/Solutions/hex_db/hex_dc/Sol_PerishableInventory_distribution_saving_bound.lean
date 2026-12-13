-- Prove2me | solution 1 for PerishableInventory.distribution_saving_bound
-- status  : ACCEPTED   (prove)
-- author  : @Ming Hu
-- created : 2026-12-13T18:51:38.299475+00:00
-- url     : https://prove2.me/submissions/6e35a32e-dd8f-4e5c-bdbb-f6ab815072f1

import Mathlib
import Definitions.hex_72.hex_da.Def_perishable_inventory_calibration
import Theorems.hex_c5.hex_86.Thm_PerishableInventory_integrated_charge_bound
import Theorems.hex_eb.hex_25.Thm_PerishableInventory_packing_recursion

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
open PerishableInventory

/-! Sketch for `distribution_saving_bound` (Steps 2 to 4 of the proof of Theorem 1, for a stock
distribution `ν` instead of the law of `Y_0` under a stationary policy). It imports the child
`integrated_charge_bound` and the PROVED item `packing_recursion`. With `Δ = B_L - B > 0`, the
level map `sL(u) = inf {y ∈ [0, z*] : g(y) ≤ B_L - u Δ}`, `X = (B_L - g)⁺ / Δ ∈ [0, 1]` (as `g ≥ B`
on all of `ℝ`), `G(v) = ν {X ≥ v}`, `A = (w / Δ) H ∘ sL` and `A'` its right derivative, the
hypothesis at `s = sL(u)`, `r = sL(v)` gives `A(u) G(v) + A'(u) ∫_u^v G ≤ Q`,
`Q = (w / Δ) ((L / k) V + e)`; the integrated charge bound gives `∫_x^1 G ≤ Q k / L`, and the
layer cake formula gives `B_L - ∫ g dν ≤ Δ ∫_0^1 G ≤ x Δ + w V + (w k / L) e`. -/

/-! ## The one-period cost `g`, packing values and the level map (copied from verified files) -/

/-! ## The one-period cost `g` -/

/-- The integrand of `g` is integrable. -/
lemma ds_int_mis (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ)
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

/-- `g` is convex. -/
lemma ds_mis_convex (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ)
    (h p : ℝ) (hh : 0 ≤ h) (hp : 0 ≤ p) :
    ConvexOn ℝ Set.univ (fun s => mismatch μ h p s) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  unfold mismatch
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((ds_int_mis μ hint h p x).const_mul a)
      ((ds_int_mis μ hint h p y).const_mul b)]
  refine integral_mono (ds_int_mis μ hint h p _)
    (((ds_int_mis μ hint h p x).const_mul a).add ((ds_int_mis μ hint h p y).const_mul b))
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

/-- `μ(D < z*) ≤ p / (p + h)`. -/
lemma ds_Iio_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (h p : ℝ) (hh : 0 < h) (hp : 0 < p) :
    (μ (Set.Iio (nvTarget μ h p))).toReal ≤ p / (p + h) := by
  have hlow : ∀ y, y < nvTarget μ h p → μ (Set.Iic y) ≤ ENNReal.ofReal (p / (p + h)) := by
    intro y hy
    rcases lt_or_ge y 0 with hy0 | hy0
    · calc μ (Set.Iic y) ≤ μ (Set.Iio 0) := measure_mono (Set.Iic_subset_Iio.2 hy0)
        _ = 0 := hμ
        _ ≤ _ := zero_le
    · rw [← ENNReal.ofReal_toReal (measure_ne_top μ (Set.Iic y))]
      apply ENNReal.ofReal_le_ofReal
      by_contra hcon
      have hmem : y ∈ {y : ℝ | 0 ≤ y ∧ p / (p + h) ≤ (μ (Set.Iic y)).toReal} :=
        ⟨hy0, (not_le.1 hcon).le⟩
      have hzy : nvTarget μ h p ≤ y := csInf_le ⟨0, fun a ha => ha.1⟩ hmem
      linarith
  have hIio : μ (Set.Iio (nvTarget μ h p)) ≤ ENNReal.ofReal (p / (p + h)) := by
    have hpos : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
    have hU : Set.Iio (nvTarget μ h p)
        = ⋃ n : ℕ, Set.Iic (nvTarget μ h p - 1 / ((n : ℝ) + 1)) := by
      ext y
      simp only [Set.mem_Iio, Set.mem_iUnion, Set.mem_Iic]
      constructor
      · intro hy
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hy)
        exact ⟨n, by linarith⟩
      · rintro ⟨n, hn⟩
        linarith [hpos n]
    have hmono : Monotone (fun n : ℕ => Set.Iic (nvTarget μ h p - 1 / ((n : ℝ) + 1))) := by
      intro a b hab
      apply Set.Iic_subset_Iic.2
      have hab' : (a : ℝ) + 1 ≤ (b : ℝ) + 1 := by
        have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
        linarith
      have : 1 / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hab'
      linarith
    rw [hU, hmono.measure_iUnion]
    exact iSup_le fun n => hlow _ (by linarith [hpos n])
  exact ENNReal.toReal_le_of_le_ofReal (div_nonneg hp.le (by linarith)) hIio

/-- `g(y) ≥ B` for every `y ≤ z*`. -/
lemma ds_mis_ge (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (h p : ℝ) (hh : 0 < h) (hp : 0 < p) (y : ℝ)
    (hy : y ≤ nvTarget μ h p) : nvCost μ h p ≤ mismatch μ h p y := by
  have hF := ds_Iio_le μ hμ h p hh hp
  unfold nvCost mismatch
  set z := nvTarget μ h p with hz
  have hF' : (μ (Set.Iio z)).toReal * (p + h) ≤ p := (le_div_iff₀ (by linarith)).1 hF
  have hI : Integrable (fun x => (Set.Iio z).indicator (fun _ => (y - z) * (p + h)) x) μ :=
    (integrable_const _).indicator measurableSet_Iio
  have hpt : ∀ x, h * max 0 (z - x) + p * max 0 (x - z)
      + (Set.Iio z).indicator (fun _ => (y - z) * (p + h)) x - (y - z) * p
        ≤ h * max 0 (y - x) + p * max 0 (x - y) := by
    intro x
    have a1 := mul_le_mul_of_nonneg_left (le_max_right 0 (y - x)) hh.le
    have a2 := mul_nonneg hp.le (le_max_left 0 (x - y))
    have a3 := mul_le_mul_of_nonneg_left (le_max_right 0 (x - y)) hp.le
    have a4 := mul_nonneg hh.le (le_max_left 0 (y - x))
    by_cases hx : x < z
    · rw [Set.indicator_of_mem (show x ∈ Set.Iio z from hx),
        max_eq_right (by linarith : (0 : ℝ) ≤ z - x), max_eq_left (by linarith : x - z ≤ 0)]
      linarith
    · rw [Set.indicator_of_notMem (show x ∉ Set.Iio z from hx),
        max_eq_left (by linarith : z - x ≤ 0), max_eq_right (by linarith : (0 : ℝ) ≤ x - z)]
      linarith
  have hmono : ∫ x, (h * max 0 (z - x) + p * max 0 (x - z)
      + (Set.Iio z).indicator (fun _ => (y - z) * (p + h)) x - (y - z) * p) ∂μ
        ≤ ∫ x, (h * max 0 (y - x) + p * max 0 (x - y)) ∂μ :=
    integral_mono (((ds_int_mis μ hint h p z).add hI).sub (integrable_const ((y - z) * p)))
      (ds_int_mis μ hint h p y) hpt
  rw [integral_sub, integral_add (ds_int_mis μ hint h p z) hI,
    integral_indicator_const _ measurableSet_Iio, integral_const, probReal_univ, smul_eq_mul,
    smul_eq_mul, one_mul, measureReal_def] at hmono
  · have hprod := mul_nonneg (sub_nonneg.2 hy) (sub_nonneg.2 hF')
    linarith
  · exact (ds_int_mis μ hint h p z).add hI
  · exact integrable_const _

/-! ## Packing values -/

theorem ds_packing_nonneg (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (n : ℕ) :
    0 ≤ packing m n d y := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have pr := packing_recursion m hm d
    by_cases hn : n < m
    · rw [pr.1 y n hn]
    · rw [not_lt] at hn
      rw [pr.2.1 y n hn]
      exact le_max_of_le_left (ih (n - 1) (by omega))

theorem ds_packing_zero_nonpos (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (hd : ∀ t, 0 ≤ d t)
    (n : ℕ) : packing m n d (fun _ => 0) ≤ 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have pr := packing_recursion m hm d
    by_cases hn : n < m
    · rw [pr.1 _ n hn]
    · rw [not_lt] at hn
      rw [pr.2.1 _ n hn]
      refine max_le (ih (n - 1) (by omega)) ?_
      have hW : windowSurplus m d (fun _ => 0) (n - m) ≤ 0 := by
        unfold windowSurplus
        have : 0 ≤ ∑ j ∈ Finset.range m, d (n - m + j) := Finset.sum_nonneg (fun j _ => hd _)
        linarith
      have hP := ih (n - m) (by omega)
      linarith

theorem ds_packing_lip (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (s t : ℝ) (n : ℕ) :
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

theorem ds_packing_meas {Ω : Type*} [MeasurableSpace Ω] (m : ℕ) (hm : 1 ≤ m)
    (D : ℕ → Ω → ℝ) (hD : ∀ k, Measurable (D k)) (s : ℝ) (n : ℕ) :
    Measurable (fun ω => packing m n (fun k => D k ω) (fun _ => s)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n m with hn | hn
    · have e : (fun ω => packing m n (fun k => D k ω) (fun _ => s)) = fun _ => 0 := by
        funext ω; exact (packing_recursion m hm _).1 _ n hn
      rw [e]; exact measurable_const
    · have e : (fun ω => packing m n (fun k => D k ω) (fun _ => s)) = fun ω =>
          max (packing m (n - 1) (fun k => D k ω) (fun _ => s))
            (packing m (n - m) (fun k => D k ω) (fun _ => s) +
              (s - ∑ j ∈ Finset.range m, D (n - m + j) ω)) := by
        funext ω; rw [(packing_recursion m hm _).2.1 _ n hn]; rfl
      rw [e]
      exact (ih _ (by omega)).max ((ih _ (by omega)).add
        (measurable_const.sub (Finset.measurable_sum _ (fun j _ => hD _))))

/-- `u ↦ P_n(u)` is convex. -/
theorem ds_packing_convex (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (n : ℕ) :
    ConvexOn ℝ Set.univ (fun u : ℝ => packing m n d (fun _ => u)) := by
  have hc := ((packing_recursion m hm d).2.2 n).1
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have := hc.2 (Set.mem_univ (fun _ : ℕ => x)) (Set.mem_univ (fun _ : ℕ => y)) ha hb hab
  have e : (a • (fun _ : ℕ => x) + b • (fun _ : ℕ => y)) = fun _ => a • x + b • y := by
    funext i; simp
  rw [e] at this
  exact this

/-- `u ↦ P_n(u)` is nondecreasing. -/
theorem ds_packing_mono (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (n : ℕ) :
    Monotone (fun u : ℝ => packing m n d (fun _ => u)) := by
  have hc := ((packing_recursion m hm d).2.2 n).2
  intro x y hxy
  exact hc (fun _ => hxy)

/-- `P_n` only depends on the first `n` demands. -/
theorem ds_packing_congr (m n : ℕ) (d d' y : ℕ → ℝ) (hd : ∀ k < n, d k = d' k) :
    packing m n d y = packing m n d' y := by
  have hW : ∀ J ∈ windowCollections m n,
      ∑ i ∈ J, windowSurplus m d y i = ∑ i ∈ J, windowSurplus m d' y i := by
    intro J hJ
    refine Finset.sum_congr rfl (fun i hi => ?_)
    unfold windowSurplus
    congr 1
    refine Finset.sum_congr rfl (fun j hj => hd _ ?_)
    have h1 := hJ.1 i hi
    have h2 := Finset.mem_range.1 hj
    omega
  unfold packing
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨J, hJ, rfl⟩
    exact ⟨J, hJ, hW J hJ⟩
  · rintro ⟨J, hJ, rfl⟩
    exact ⟨J, hJ, (hW J hJ).symm⟩

theorem ds_int_convex {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (F : ℝ → Ω → ℝ)
    (hI : ∀ u, Integrable (F u) P) (hc : ∀ ω, ConvexOn ℝ Set.univ (fun u => F u ω))
    (k : ℝ) (hk : 0 < k) :
    ConvexOn ℝ Set.univ (fun u => (∫ ω, F u ω ∂P) / k) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have hle : ∫ ω, F (a * x + b * y) ω ∂P ≤ ∫ ω, (a * F x ω + b * F y ω) ∂P := by
    refine integral_mono (hI _) (((hI x).const_mul a).add ((hI y).const_mul b)) (fun ω => ?_)
    have := (hc ω).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    simpa only [smul_eq_mul] using this
  rw [integral_add ((hI x).const_mul a) ((hI y).const_mul b), integral_const_mul,
    integral_const_mul] at hle
  have e : a * ((∫ ω, F x ω ∂P) / k) + b * ((∫ ω, F y ω ∂P) / k) =
      (a * ∫ ω, F x ω ∂P + b * ∫ ω, F y ω ∂P) / k := by ring
  rw [e]
  exact div_le_div_of_nonneg_right hle hk.le

theorem ds_int_mono {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (F : ℝ → Ω → ℝ)
    (hI : ∀ u, Integrable (F u) P) (hc : ∀ ω, Monotone (fun u => F u ω))
    (k : ℝ) (hk : 0 < k) :
    Monotone (fun u => (∫ ω, F u ω ∂P) / k) := by
  intro x y hxy
  exact div_le_div_of_nonneg_right (integral_mono (hI x) (hI y) (fun ω => hc ω hxy)) hk.le

/-- A right derivative of a nondecreasing function is nonnegative. -/
theorem ds_deriv_nonneg (f : ℝ → ℝ) (x d : ℝ) (hf : HasDerivWithinAt f d (Set.Ioi x) x)
    (hmono : ∀ y, x < y → f x ≤ f y) : 0 ≤ d := by
  have ht := (hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi).mp hf
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.2 (hmono y hy)) (sub_nonneg.2 (le_of_lt hy))

/-! ## The level map `sL` -/

/-- `sL(u)`: the smallest `y ∈ [0, z]` with `g(y) ≤ B_L - u Δ`. -/
noncomputable def ds_sL (g : ℝ → ℝ) (z BL Δ u : ℝ) : ℝ :=
  sInf {y : ℝ | y ∈ Set.Icc 0 z ∧ g y ≤ BL - u * Δ}

section
variable (g : ℝ → ℝ) (z BL Δ : ℝ)

theorem ds_sL_le (u y : ℝ) (hy : y ∈ Set.Icc 0 z) (hgy : g y ≤ BL - u * Δ) :
    ds_sL g z BL Δ u ≤ y :=
  csInf_le ⟨0, fun _ ha => ha.1.1⟩ ⟨hy, hgy⟩

theorem ds_sL_nonempty (hz : 0 ≤ z) (hgz : g z ≤ BL - Δ) (hΔ : 0 < Δ) (u : ℝ) (hu : u ≤ 1) :
    {y : ℝ | y ∈ Set.Icc 0 z ∧ g y ≤ BL - u * Δ}.Nonempty :=
  ⟨z, ⟨hz, le_rfl⟩, by nlinarith⟩

theorem ds_sL_mem (hg : Continuous g) (hz : 0 ≤ z) (hgz : g z ≤ BL - Δ) (hΔ : 0 < Δ)
    (u : ℝ) (hu : u ≤ 1) :
    ds_sL g z BL Δ u ∈ Set.Icc 0 z ∧ g (ds_sL g z BL Δ u) ≤ BL - u * Δ := by
  have hcl : IsClosed {y : ℝ | y ∈ Set.Icc 0 z ∧ g y ≤ BL - u * Δ} :=
    isClosed_Icc.inter (isClosed_le hg continuous_const)
  exact hcl.csInf_mem (ds_sL_nonempty g z BL Δ hz hgz hΔ u hu) ⟨0, fun _ ha => ha.1.1⟩

theorem ds_sL_mono (hg : Continuous g) (hz : 0 ≤ z) (hgz : g z ≤ BL - Δ) (hΔ : 0 < Δ)
    (u v : ℝ) (huv : u ≤ v) (hv : v ≤ 1) :
    ds_sL g z BL Δ u ≤ ds_sL g z BL Δ v := by
  obtain ⟨h1, h2⟩ := ds_sL_mem g z BL Δ hg hz hgz hΔ v hv
  exact ds_sL_le g z BL Δ u _ h1 (by nlinarith)

theorem ds_sL_convex (hg : Continuous g) (hgc : ConvexOn ℝ Set.univ g) (hz : 0 ≤ z)
    (hgz : g z ≤ BL - Δ) (hΔ : 0 < Δ) :
    ConvexOn ℝ (Set.Icc 0 1) (ds_sL g z BL Δ) := by
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
  obtain ⟨hx1, hx2⟩ := ds_sL_mem g z BL Δ hg hz hgz hΔ x hx.2
  obtain ⟨hy1, hy2⟩ := ds_sL_mem g z BL Δ hg hz hgz hΔ y hy.2
  simp only [smul_eq_mul]
  apply ds_sL_le
  · have k1 := mul_le_mul_of_nonneg_left hx1.2 ha
    have k2 := mul_le_mul_of_nonneg_left hy1.2 hb
    have k3 := mul_nonneg ha hx1.1
    have k4 := mul_nonneg hb hy1.1
    constructor
    · linarith
    · have : a * z + b * z = z := by rw [← add_mul, hab, one_mul]
      linarith
  · have hc := hgc.2 (Set.mem_univ (ds_sL g z BL Δ x)) (Set.mem_univ (ds_sL g z BL Δ y))
      ha hb hab
    simp only [smul_eq_mul] at hc
    have k1 := mul_le_mul_of_nonneg_left hx2 ha
    have k2 := mul_le_mul_of_nonneg_left hy2 hb
    have e : a * (BL - x * Δ) + b * (BL - y * Δ) = BL - (a * x + b * y) * Δ := by
      have hb' : b = 1 - a := by linarith
      subst hb'; ring
    linarith

theorem ds_sL_cont1 (hg : Continuous g) (hz : 0 ≤ z) (hgz : g z ≤ BL - Δ) (hΔ : 0 < Δ) :
    ContinuousWithinAt (ds_sL g z BL Δ) (Set.Iic 1) 1 := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨hs1, hgs1⟩ := ds_sL_mem g z BL Δ hg hz hgz hΔ 1 le_rfl
  suffices H : ∃ δ > 0, ∀ x, x ≤ 1 → 1 - x < δ →
      ds_sL g z BL Δ 1 - ε / 2 ≤ ds_sL g z BL Δ x by
    obtain ⟨δ, hδ, hH⟩ := H
    refine ⟨δ, hδ, fun {x} hx hxd => ?_⟩
    have hx' : x ≤ 1 := hx
    rw [Real.dist_eq, abs_lt] at hxd
    have h1 := hH x hx' (by linarith [hxd.1])
    have h2 := ds_sL_mono g z BL Δ hg hz hgz hΔ x 1 hx' le_rfl
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  by_cases ha : ds_sL g z BL Δ 1 - ε / 2 < 0
  · exact ⟨1, one_pos, fun x hx _ =>
      ha.le.trans (ds_sL_mem g z BL Δ hg hz hgz hΔ x hx).1.1⟩
  · rw [not_lt] at ha
    obtain ⟨y₀, hy₀, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 ha)
      hg.continuousOn
    have hgy₀ : BL - 1 * Δ < g y₀ := by
      by_contra hc
      rw [not_lt] at hc
      have := ds_sL_le g z BL Δ 1 y₀ ⟨hy₀.1, by linarith [hy₀.2, hs1.2]⟩ hc
      linarith [hy₀.2]
    refine ⟨(g y₀ - (BL - Δ)) / Δ, div_pos (by linarith) hΔ, fun x hx hxd => ?_⟩
    apply le_csInf (ds_sL_nonempty g z BL Δ hz hgz hΔ x hx)
    rintro y ⟨hy, hgy⟩
    by_contra hya
    rw [not_le] at hya
    have h1 := (isMinOn_iff.mp hmin) y ⟨hy.1, hya.le⟩
    have h2 : (1 - x) * Δ < g y₀ - (BL - Δ) := by rwa [lt_div_iff₀ hΔ] at hxd
    nlinarith

end

/-! ## Layer cake -/

theorem ds_layer {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → ℝ) (hZ : Measurable Z) (c : ℝ) (h0 : ∀ ω, 0 ≤ Z ω) (hc : ∀ ω, Z ω ≤ c) :
    ∫ ω, Z ω ∂P = ∫ t in Set.Ioc 0 c, (P {ω | t ≤ Z ω}).toReal := by
  have hint : Integrable Z P := Integrable.of_bound hZ.aestronglyMeasurable c
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (h0 ω)]; exact hc ω)
  rw [hint.integral_eq_integral_Ioc_meas_le (ae_of_all _ h0) (ae_of_all _ hc)]
  rfl

theorem ds_layer_Z {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hX : Measurable X) (u v : ℝ) (huv : u ≤ v) :
    ∫ ω, max 0 (min (X ω) v - u) ∂P = ∫ a in u..v, (P {ω | a ≤ X ω}).toReal := by
  have hZm : Measurable (fun ω => max 0 (min (X ω) v - u)) :=
    measurable_const.max ((hX.min measurable_const).sub measurable_const)
  rw [ds_layer P _ hZm (v - u) (fun ω => le_max_left _ _)
    (fun ω => max_le (by linarith) (by linarith [min_le_right (X ω) v]))]
  have e1 : ∫ a in u..v, (P {ω | a ≤ X ω}).toReal =
      ∫ t in (0 : ℝ)..(v - u), (P {ω | t + u ≤ X ω}).toReal := by
    rw [intervalIntegral.integral_comp_add_right (fun a => (P {ω | a ≤ X ω}).toReal) u,
      zero_add, sub_add_cancel]
  rw [e1, intervalIntegral.integral_of_le (by linarith)]
  refine setIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
  have hset : {ω | t ≤ max 0 (min (X ω) v - u)} = {ω | t + u ≤ X ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h1
      rcases le_max_iff.1 h1 with h2 | h2
      · linarith [ht.1]
      · linarith [min_le_left (X ω) v]
    · intro h1
      apply le_max_of_le_right
      have : t + u ≤ min (X ω) v := le_min h1 (by linarith [ht.2])
      linarith
  rw [hset]

theorem ds_layer_X {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hX : Measurable X) (h0 : ∀ ω, 0 ≤ X ω) (h1 : ∀ ω, X ω ≤ 1) :
    ∫ ω, X ω ∂P = ∫ a in (0 : ℝ)..1, (P {ω | a ≤ X ω}).toReal := by
  rw [ds_layer P X hX 1 h0 h1, intervalIntegral.integral_of_le zero_le_one]


/-- Right subgradient of `g` at `s`. -/
lemma ds_g_right (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ)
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
    integral_mono (((ds_int_mis μ hint h p s).add hI).sub (integrable_const ((y - s) * p)))
      (ds_int_mis μ hint h p y) hpt
  rw [integral_sub, integral_add (ds_int_mis μ hint h p s) hI,
    integral_indicator_const _ measurableSet_Iic, integral_const, probReal_univ, smul_eq_mul,
    smul_eq_mul, one_mul, measureReal_def] at hmono
  · linarith
  · exact (ds_int_mis μ hint h p s).add hI
  · exact integrable_const _

/-- The newsvendor target meets the critical fractile: `p / (p + h) ≤ F(z*)`. -/
theorem ds_cdf_ge (μ : Measure ℝ) [IsProbabilityMeasure μ] (h p : ℝ) (hh : 0 < h)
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

/-- `g(min y z*) ≤ g(y)`. -/
lemma ds_D_meas {μ : Measure ℝ} (S : DemandEnv μ) (t : ℕ) : Measurable (S.D t) :=
  (S.meas t).mono (S.𝓕.le (t + 1)) le_rfl

/-- The demands of an environment are almost surely nonnegative. -/
lemma ds_demand_nonneg {μ : Measure ℝ} (hμ : μ (Set.Iio 0) = 0) (S : DemandEnv μ) :
    ∀ᵐ ω ∂S.P, ∀ t, 0 ≤ S.D t ω := by
  rw [ae_all_iff]
  intro t
  have h1 : S.P (S.D t ⁻¹' Set.Iio 0) = 0 := by
    have := Measure.map_apply (μ := S.P) (ds_D_meas S t) (measurableSet_Iio (a := (0 : ℝ)))
    rw [S.law t, hμ] at this
    exact this.symm
  rw [ae_iff]
  have hset : {ω | ¬ 0 ≤ S.D t ω} = S.D t ⁻¹' Set.Iio 0 := by
    ext ω; simp
  rw [hset]; exact h1


/-! ## New facts -/

/-- `g ≥ B` on all of `ℝ`. -/
lemma ds_mis_ge_all (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (h p : ℝ) (hh : 0 < h) (hp : 0 < p) (y : ℝ) :
    nvCost μ h p ≤ mismatch μ h p y := by
  rcases le_total y (nvTarget μ h p) with hy | hy
  · exact ds_mis_ge μ hμ hint h p hh hp y hy
  · have h1 := ds_g_right μ hint h p hh.le hp.le (nvTarget μ h p) y hy
    have h2 := mul_le_mul_of_nonneg_left (ds_cdf_ge μ h p hh hp) (by linarith : (0 : ℝ) ≤ p + h)
    have e : (p + h) * (p / (p + h)) = p := by field_simp
    have h3 := mul_nonneg (sub_nonneg.2 hy)
      (by linarith : (0 : ℝ) ≤ (p + h) * (μ (Set.Iic (nvTarget μ h p))).toReal - p)
    show mismatch μ h p (nvTarget μ h p) ≤ mismatch μ h p y
    linarith

lemma ds_int_packing {μ : Measure ℝ} (hμ : μ (Set.Iio 0) = 0) (m : ℕ) (hm : 1 ≤ m)
    (S : DemandEnv μ) (L : ℕ) (u : ℝ) :
    Integrable (fun ω => packing m L (fun k => S.D k ω) (fun _ => u)) S.P := by
  refine Integrable.of_bound (ds_packing_meas m hm (fun k ω => S.D k ω)
    (fun k => ds_D_meas S k) u L).aestronglyMeasurable (L * |u|)
    ((ds_demand_nonneg hμ S).mono (fun ω hω => ?_))
  have h1 := ds_packing_nonneg m hm (fun k => S.D k ω) (fun _ => u) L
  have h2 := ds_packing_zero_nonpos m hm (fun k => S.D k ω) hω L
  have h3 := ds_packing_lip m hm (fun k => S.D k ω) u 0 L
  rw [sub_zero] at h3
  have h4 := le_abs_self (packing m L (fun k => S.D k ω) (fun _ => u) -
    packing m L (fun k => S.D k ω) (fun _ => 0))
  rw [Real.norm_eq_abs, abs_of_nonneg h1]
  linarith

lemma ds_real_Q (Lr k Δ w V e : ℝ) (hL : 0 < Lr) (hk : 0 < k) (hΔ : 0 < Δ) :
    w / Δ * (Lr / k * V + e) * (k / Lr) = w / Δ * (V + k / Lr * e) := by
  field_simp

lemma ds_real_split (Δ x w c : ℝ) (hΔ : 0 < Δ) : Δ * (x + w / Δ * c) = Δ * x + w * c := by
  field_simp

/-! ## Main result -/

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ)
    (hh : 0 < h) (hp : 0 < p) (hw : 0 ≤ w) (S : DemandEnv μ) (L : ℕ) (hL : m ≤ L)
    (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (hψ : Real.exp 1 * (1 - x) * x ^ (x / (1 - x)) = ((L - m + 1 : ℕ) : ℝ) / L)
    (s₀ : ℝ) (hs₀ : s₀ ∈ Set.Icc 0 (nvTarget μ h p))
    (hmin : ∀ s ∈ Set.Icc 0 (nvTarget μ h p),
      blockObjective S m L h p w s₀ ≤ blockObjective S m L h p w s)
    (H : ℝ → ℝ)
    (hH : ∀ u : ℝ, H u =
      (∫ ω, packing m L (fun k => S.D k ω) (fun _ => u) ∂S.P) / ((L - m + 1 : ℕ) : ℝ))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ν (Set.Iio 0) = 0)
    (hgν : Integrable (fun y => mismatch μ h p y) ν) (V e : ℝ) (hV : 0 ≤ V) (he : 0 ≤ e)
    (hcharge : ∀ s r : ℝ, 0 ≤ s → s ≤ r → r ≤ nvTarget μ h p →
      H s * (ν (Set.Ici r)).toReal +
          derivWithin H (Set.Ici s) s * ∫ y, min (max 0 (y - s)) (r - s) ∂ν
        ≤ (L : ℝ) / ((L - m + 1 : ℕ) : ℝ) * V + e) :
    (1 - x) * (blockObjective S m L h p w s₀ - nvCost μ h p)
      ≤ ∫ y, mismatch μ h p y ∂ν + w * V - nvCost μ h p
        + w * ((L - m + 1 : ℕ) : ℝ) / L * e := by
  -- notation
  set z := nvTarget μ h p with hz_def
  set B := nvCost μ h p with hB_def
  set BL := blockObjective S m L h p w s₀ with hBL_def
  have hk : (0 : ℝ) < ((L - m + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos _)
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
  have hz0 : 0 ≤ z := Real.sInf_nonneg (fun y hy => hy.1)
  set g : ℝ → ℝ := fun s => mismatch μ h p s with hg_def
  have hgB : ∀ y, B ≤ g y := fun y => ds_mis_ge_all μ hμ hint h p hh hp y
  have hgint : B ≤ ∫ y, g y ∂ν := by
    have := integral_mono (integrable_const B) hgν (fun y => hgB y)
    rwa [integral_const, probReal_univ, smul_eq_mul, one_mul] at this
  have hwV : 0 ≤ w * V := mul_nonneg hw hV
  have hwe : 0 ≤ w * ((L - m + 1 : ℕ) : ℝ) / L * e := by positivity
  rcases le_or_gt (BL - B) 0 with hΔ0 | hΔ0
  · -- `Δ ≤ 0`: the left side is at most `0`, the right side at least `0`
    have hl : (1 - x) * (BL - B) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hΔ0
    linarith
  -- `Δ > 0`
  set Δ := BL - B with hΔ_def
  have hΔpos : 0 < Δ := hΔ0
  have hgconv : ConvexOn ℝ Set.univ g := ds_mis_convex μ hint h p hh.le hp.le
  have hgcont : Continuous g := continuousOn_univ.1 (hgconv.continuousOn isOpen_univ)
  have hgz : g z ≤ BL - Δ := by
    have e1 : BL - Δ = B := by rw [hΔ_def]; ring
    rw [e1]
    exact le_of_eq rfl
  -- the expected packing value `H`
  have hPint : ∀ u : ℝ, Integrable (fun ω => packing m L (fun k => S.D k ω) (fun _ => u)) S.P :=
    fun u => ds_int_packing hμ m hm S L u
  have hHe : H = fun u =>
      (∫ ω, packing m L (fun k => S.D k ω) (fun _ => u) ∂S.P) / ((L - m + 1 : ℕ) : ℝ) :=
    funext hH
  have hHconv : ConvexOn ℝ Set.univ H := by
    rw [hHe]
    exact ds_int_convex S.P (fun u ω => packing m L (fun k => S.D k ω) (fun _ => u)) hPint
      (fun ω => ds_packing_convex m hm _ L) _ hk
  have hHmono : Monotone H := by
    rw [hHe]
    exact ds_int_mono S.P (fun u ω => packing m L (fun k => S.D k ω) (fun _ => u)) hPint
      (fun ω => ds_packing_mono m hm _ L) _ hk
  have hHcont : Continuous H := continuousOn_univ.1 (hHconv.continuousOn isOpen_univ)
  have hHnn : ∀ u, 0 ≤ H u := fun u => by
    rw [hH u]
    exact div_nonneg (integral_nonneg (fun ω => ds_packing_nonneg m hm _ _ L)) hk.le
  have hJ : ∀ s, blockObjective S m L h p w s = g s + w * H s := by
    intro s
    unfold blockObjective
    rw [hH s]
    simp only [hg_def]
    ring
  have hHd : ∀ s, HasDerivWithinAt H (derivWithin H (Set.Ici s) s) (Set.Ici s) s := fun s =>
    (differentiableWithinAt_Ioi_iff_Ici.1 (hHconv.differentiableWithinAt_Ioi_of_mem_interior
      (by rw [interior_univ]; exact Set.mem_univ s))).hasDerivWithinAt
  have hHd_nn : ∀ s, 0 ≤ derivWithin H (Set.Ici s) s := fun s =>
    ds_deriv_nonneg H s _ ((hHd s).mono Set.Ioi_subset_Ici_self) (fun y hy => hHmono hy.le)
  -- the level map `sL`
  set sL : ℝ → ℝ := ds_sL g z BL Δ with hsL_def
  have hsLmem : ∀ u, u ≤ 1 → sL u ∈ Set.Icc 0 z ∧ g (sL u) ≤ BL - u * Δ := fun u hu =>
    ds_sL_mem g z BL Δ hgcont hz0 hgz hΔpos u hu
  have hsLle : ∀ u y, y ∈ Set.Icc 0 z → g y ≤ BL - u * Δ → sL u ≤ y := fun u y hy hgy =>
    ds_sL_le g z BL Δ u y hy hgy
  have hsLmono : ∀ u v, u ≤ v → v ≤ 1 → sL u ≤ sL v := fun u v huv hv =>
    ds_sL_mono g z BL Δ hgcont hz0 hgz hΔpos u v huv hv
  have hsLconv : ConvexOn ℝ (Set.Icc 0 1) sL := ds_sL_convex g z BL Δ hgcont hgconv hz0 hgz hΔpos
  have hsLc1 : ContinuousWithinAt sL (Set.Iic 1) 1 := ds_sL_cont1 g z BL Δ hgcont hz0 hgz hΔpos
  have hsLd : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt sL (derivWithin sL (Set.Ioi u) u) (Set.Ioi u) u := by
    intro u hu
    exact hsLconv.hasDerivWithinAt_rightDeriv_of_mem_interior (by rw [interior_Icc]; exact hu)
  -- the scaled saving `X` and its tail function `G` under `ν`
  set X : ℝ → ℝ := fun y => max 0 (BL - g y) / Δ with hX_def
  have hXm : Measurable X :=
    (measurable_const.max (measurable_const.sub hgcont.measurable)).div_const Δ
  have hX0 : ∀ y, 0 ≤ X y := fun y => div_nonneg (le_max_left _ _) hΔpos.le
  have hX1 : ∀ y, X y ≤ 1 := fun y => by
    show max 0 (BL - g y) / Δ ≤ 1
    rw [div_le_one hΔpos]
    have := hgB y
    exact max_le hΔpos.le (by rw [hΔ_def]; linarith)
  have hXY : ∀ v, 0 < v → ∀ y, 0 ≤ y → v ≤ X y → sL v ≤ y := by
    intro v hv y hy0 hvX
    have hv1 : v ≤ 1 := hvX.trans (hX1 y)
    rcases le_or_gt y z with hyz | hyz
    · apply hsLle v y ⟨hy0, hyz⟩
      have h1 : v * Δ ≤ max 0 (BL - g y) := (le_div_iff₀ hΔpos).1 hvX
      rcases le_max_iff.1 h1 with h2 | h2
      · nlinarith [mul_pos hv hΔpos]
      · linarith
    · exact (hsLmem v hv1).1.2.trans hyz.le
  have hae : ∀ᵐ y ∂ν, 0 ≤ y := by
    rw [ae_iff]
    have e1 : {y : ℝ | ¬ 0 ≤ y} = Set.Iio 0 := by ext y; simp
    rw [e1]; exact hν
  set G : ℝ → ℝ := fun v => (ν {y | v ≤ X y}).toReal with hG_def
  set A : ℝ → ℝ := fun u => w / Δ * H (sL u) with hA_def
  set A' : ℝ → ℝ := fun u =>
    w / Δ * (derivWithin H (Set.Ici (sL u)) (sL u) * derivWithin sL (Set.Ioi u) u) with hA'_def
  set Q : ℝ := w / Δ * ((L : ℝ) / ((L - m + 1 : ℕ) : ℝ) * V + e) with hQ_def
  have hc0 : 0 ≤ w / Δ := div_nonneg hw hΔpos.le
  have hG01 : ∀ v, 0 ≤ G v ∧ G v ≤ 1 := fun v => ⟨ENNReal.toReal_nonneg, measureReal_le_one⟩
  have hGi : IntervalIntegrable G MeasureTheory.volume 0 1 := by
    apply Antitone.intervalIntegrable
    intro v v' hvv'
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (fun y (hy : v' ≤ X y) => hvv'.trans hy))
  have hAu : ∀ u ∈ Set.Ioc (0 : ℝ) 1, u ≤ A u := by
    intro u hu
    obtain ⟨h1, h2⟩ := hsLmem u hu.2
    have h3 := hmin (sL u) h1
    rw [hJ (sL u)] at h3
    have h4 : u * Δ ≤ w * H (sL u) := by linarith
    show u ≤ w / Δ * H (sL u)
    rw [div_mul_eq_mul_div, le_div_iff₀ hΔpos]
    linarith
  have hAc : ContinuousOn A (Set.Ioc 0 1) := by
    have hsLcont : ContinuousOn sL (Set.Ioc 0 1) :=
      (hsLconv.subset Set.Ioc_subset_Icc_self (convex_Ioc 0 1)).continuousOn_Ioc hsLc1
    exact continuousOn_const.mul (hHcont.comp_continuousOn hsLcont)
  have hAv : ConvexOn ℝ (Set.Ioc 0 1) A := by
    refine ⟨convex_Ioc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
    have hc := hsLconv.2 (Set.Ioc_subset_Icc_self hx) (Set.Ioc_subset_Icc_self hy) ha hb hab
    have h1 := hHmono hc
    have h2 := hHconv.2 (Set.mem_univ (sL x)) (Set.mem_univ (sL y)) ha hb hab
    simp only [smul_eq_mul] at h1 h2 ⊢
    show w / Δ * H (sL (a * x + b * y)) ≤ a * (w / Δ * H (sL x)) + b * (w / Δ * H (sL y))
    have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) hc0
    linarith
  have hA' : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivWithinAt A (A' u) (Set.Ici u) u := by
    intro u hu
    have h1 : HasDerivWithinAt sL (derivWithin sL (Set.Ioi u) u) (Set.Ioo u 1) u :=
      (hsLd u hu).mono Set.Ioo_subset_Ioi_self
    have hmaps : Set.MapsTo sL (Set.Ioo u 1) (Set.Ici (sL u)) := fun t ht =>
      hsLmono u t ht.1.le ht.2.le
    have h2 := (hHd (sL u)).comp u h1 hmaps
    have h3 := (h2.mono_of_mem_nhdsWithin (Ioo_mem_nhdsGT hu.2)).Ici_of_Ioi
    exact h3.const_mul (w / Δ)
  -- the joint charge inequality, from the hypothesis on `ν`
  have hjoint : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ∀ v ∈ Set.Icc u 1,
      A u * G v + A' u * ∫ a in u..v, G a ≤ Q := by
    intro u hu v hv
    have hu1 : u ≤ 1 := hu.2.le
    have hv1 : v ≤ 1 := hv.2
    have huv : u ≤ v := hv.1
    have hv0 : 0 < v := hu.1.trans_le huv
    have hs := hsLmem u hu1
    have hr := hsLmem v hv1
    have hsr : sL u ≤ sL v := hsLmono u v huv hv1
    have hL2 := hcharge (sL u) (sL v) hs.1.1 hsr hr.1.2
    have hGv : G v ≤ (ν (Set.Ici (sL v))).toReal := by
      apply ENNReal.toReal_mono (measure_ne_top _ _)
      calc ν {y | v ≤ X y} ≤ ν (Set.Ici (sL v) ∪ Set.Iio 0) := by
            refine measure_mono (fun y (hy : v ≤ X y) => ?_)
            rcases le_or_gt 0 y with hy0 | hy0
            · exact Or.inl (hXY v hv0 y hy0 hy)
            · exact Or.inr hy0
        _ ≤ ν (Set.Ici (sL v)) + ν (Set.Iio 0) := measure_union_le _ _
        _ = ν (Set.Ici (sL v)) := by rw [hν, add_zero]
    have hZ : ∫ a in u..v, G a = ∫ y, max 0 (min (X y) v - u) ∂ν :=
      (ds_layer_Z ν X hXm u v huv).symm
    have hpt : ∀ᵐ y ∂ν, derivWithin sL (Set.Ioi u) u * max 0 (min (X y) v - u) ≤
        min (max 0 (y - sL u)) (sL v - sL u) := by
      filter_upwards [hae] with y hy0
      have hR0 : 0 ≤ min (max 0 (y - sL u)) (sL v - sL u) :=
        le_min (le_max_left _ _) (by linarith)
      by_cases hXu : X y ≤ u
      · have : max 0 (min (X y) v - u) = 0 :=
          max_eq_left (by linarith [min_le_left (X y) v])
        rw [this, mul_zero]
        exact hR0
      · rw [not_le] at hXu
        obtain ⟨t, ht⟩ : ∃ t, t = min (X y) v := ⟨_, rfl⟩
        rw [← ht]
        have htu : u ≤ t := by rw [ht]; exact le_min hXu.le huv
        have htv : t ≤ v := by rw [ht]; exact min_le_right _ _
        have htX : t ≤ X y := by rw [ht]; exact min_le_left _ _
        rw [max_eq_right (by linarith)]
        have hslope : derivWithin sL (Set.Ioi u) u * (t - u) ≤ sL t - sL u := by
          rcases eq_or_lt_of_le htu with heq | hlt
          · rw [← heq]; simp
          · have := hsLconv.le_slope_of_hasDerivWithinAt_Ioi ⟨hu.1.le, hu1⟩
              ⟨by linarith [hu.1], by linarith⟩ hlt (hsLd u hu)
            rw [slope_def_field, le_div_iff₀ (by linarith)] at this
            linarith
        have h1 : sL t ≤ sL v := hsLmono t v htv hv1
        have h2 : sL t ≤ y := hXY t (by linarith [hu.1]) y hy0 htX
        exact le_min (le_trans (by linarith) (le_max_right _ _)) (by linarith)
    have hZint : Integrable (fun y => max 0 (min (X y) v - u)) ν := by
      refine Integrable.of_bound (measurable_const.max
        ((hXm.min measurable_const).sub measurable_const)).aestronglyMeasurable 1
        (ae_of_all _ fun y => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (by linarith [min_le_left (X y) v, hX1 y, hu.1])
    have hRint : Integrable (fun y => min (max 0 (y - sL u)) (sL v - sL u)) ν := by
      refine Integrable.of_bound ((measurable_const.max (measurable_id.sub
        measurable_const)).min measurable_const).aestronglyMeasurable (sL v - sL u)
        (ae_of_all _ fun y => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (le_max_left _ _) (by linarith))]
      exact min_le_right _ _
    have hE : derivWithin sL (Set.Ioi u) u * ∫ y, max 0 (min (X y) v - u) ∂ν ≤
        ∫ y, min (max 0 (y - sL u)) (sL v - sL u) ∂ν := by
      rw [← integral_const_mul]
      exact integral_mono_ae (hZint.const_mul _) hRint hpt
    have hfirst : A u * G v ≤ w / Δ * (H (sL u) * (ν (Set.Ici (sL v))).toReal) := by
      show w / Δ * H (sL u) * G v ≤ _
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hGv (hHnn _)) hc0
    have hsecond : A' u * ∫ a in u..v, G a ≤ w / Δ * (derivWithin H (Set.Ici (sL u)) (sL u) *
        ∫ y, min (max 0 (y - sL u)) (sL v - sL u) ∂ν) := by
      show w / Δ * (derivWithin H (Set.Ici (sL u)) (sL u) * derivWithin sL (Set.Ioi u) u) *
        ∫ a in u..v, G a ≤ _
      rw [hZ]
      have := mul_le_mul_of_nonneg_left hE (mul_nonneg hc0 (hHd_nn (sL u)))
      calc w / Δ * (derivWithin H (Set.Ici (sL u)) (sL u) * derivWithin sL (Set.Ioi u) u) *
            ∫ y, max 0 (min (X y) v - u) ∂ν
          = w / Δ * derivWithin H (Set.Ici (sL u)) (sL u) * (derivWithin sL (Set.Ioi u) u *
            ∫ y, max 0 (min (X y) v - u) ∂ν) := by ring
        _ ≤ w / Δ * derivWithin H (Set.Ici (sL u)) (sL u) *
            ∫ y, min (max 0 (y - sL u)) (sL v - sL u) ∂ν := this
        _ = _ := by ring
    have hsum := mul_le_mul_of_nonneg_left hL2 hc0
    have e1 : w / Δ * (H (sL u) * (ν (Set.Ici (sL v))).toReal) +
        w / Δ * (derivWithin H (Set.Ici (sL u)) (sL u) *
          ∫ y, min (max 0 (y - sL u)) (sL v - sL u) ∂ν) =
        w / Δ * (H (sL u) * (ν (Set.Ici (sL v))).toReal +
          derivWithin H (Set.Ici (sL u)) (sL u) *
            ∫ y, min (max 0 (y - sL u)) (sL v - sL u) ∂ν) := by ring
    linarith
  -- the integrated charge bound
  have hic := integrated_charge_bound G A A' Q x hx0 hx1 (fun v => (hG01 v).1) hGi hAu hAc hAv
    hA' hjoint
  rw [hψ, hQ_def, ds_real_Q _ _ _ _ _ _ hL0 hk hΔpos] at hic
  have hGi1 : IntervalIntegrable G MeasureTheory.volume 0 x :=
    hGi.mono_set (by
      rw [Set.uIcc_of_le hx0.le, Set.uIcc_of_le zero_le_one]
      exact Set.Icc_subset_Icc le_rfl hx1.le)
  have hGi2 : IntervalIntegrable G MeasureTheory.volume x 1 :=
    hGi.mono_set (by
      rw [Set.uIcc_of_le hx1.le, Set.uIcc_of_le zero_le_one]
      exact Set.Icc_subset_Icc hx0.le le_rfl)
  have h0x : ∫ v in (0 : ℝ)..x, G v ≤ x := by
    have := intervalIntegral.integral_mono_on hx0.le hGi1
      (intervalIntegrable_const (c := (1 : ℝ))) (fun v _ => (hG01 v).2)
    simpa using this
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hGi1 hGi2
  have hG1 : Δ * ∫ v in (0 : ℝ)..1, G v ≤
      Δ * x + w * (V + ((L - m + 1 : ℕ) : ℝ) / L * e) := by
    rw [← hsplit, ← ds_real_split _ x _ _ hΔpos]
    exact mul_le_mul_of_nonneg_left (add_le_add h0x hic) hΔpos.le
  -- the saving is at most `Δ ∫ G` (layer cake)
  have hXint : Integrable X ν := Integrable.of_bound hXm.aestronglyMeasurable 1
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (hX0 y)]; exact hX1 y)
  have hsave : ∫ y, (BL - g y) ∂ν ≤ ∫ y, Δ * X y ∂ν := by
    refine integral_mono ((integrable_const BL).sub hgν) (hXint.const_mul Δ) (fun y => ?_)
    show BL - g y ≤ Δ * (max 0 (BL - g y) / Δ)
    rw [mul_div_cancel₀ _ hΔpos.ne']
    exact le_max_right _ _
  rw [integral_sub (integrable_const BL) hgν, integral_const, probReal_univ, smul_eq_mul,
    one_mul, integral_const_mul, ds_layer_X ν X hXm hX0 hX1] at hsave
  have e2 : (1 - x) * Δ = Δ - Δ * x := by ring
  have e3 : w * (V + ((L - m + 1 : ℕ) : ℝ) / L * e) =
      w * V + w * ((L - m + 1 : ℕ) : ℝ) / L * e := by ring
  have e4 : Δ = BL - B := rfl
  show (1 - x) * Δ ≤ ∫ y, g y ∂ν + w * V - B + w * ((L - m + 1 : ℕ) : ℝ) / L * e
  linarith
