-- Prove2me | solution 1 for PerishableInventory.newsvendor_cap
-- status  : ACCEPTED   (prove)
-- author  : @Ming Hu
-- created : 2026-12-14T04:07:47.586156+00:00
-- url     : https://prove2.me/submissions/3b6e2ddc-af98-4177-92e5-917816208cb2

import Mathlib
import Definitions.hex_66.hex_49.Def_perishable_inventory_onhand
import Theorems.hex_db.hex_41.Thm_PerishableInventory_base_stock_average_cost
import Theorems.hex_86.hex_36.Thm_PerishableInventory_expiry_rate_shape
import Theorems.hex_eb.hex_25.Thm_PerishableInventory_packing_recursion
import Theorems.hex_44.hex_c6.Thm_PerishableInventory_fifo_expiry_eq_packing

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
open PerishableInventory

/-! `newsvendor_cap` (Section 3.2 and Online Appendix A.3, first paragraph).

Cap. Given a policy with stock after ordering `Y_t`, the capped policy requests
`min(Y_t, z*)`, an `𝓕_t`-measurable target. Requesting `Y_t` itself reproduces the original
dynamics (`ra_preInv_Y`), so by `fifo_expiry_eq_packing` and the monotonicity of packing in the
requests (`packing_recursion`), the capped store's total expiry is at most the original one.
The capped stock lies in `[min(Y_t, z*), z*]`, where `g` is at most `g(Y_t)`; freezing `D_t`
against `𝓕_t` turns the expected holding and lost-sales cost into `E g(stock)`.

Existence. The cost of a constant target does not depend on the environment (the first `n`
demands have law `μ^n` in every environment), targets below `0` act as `0`, and targets above
`z*` cost at least as much as `z*`. The cost `g(s) + w W(s)` is continuous on `[0, z*]`
(`W` is Lipschitz by `expiry_rate_shape`), so it has a minimizer there, which attains
`C₁ = menuCost μ m h p w 1`. -/

/-! ## Pathwise FIFO facts -/

lemma ra_preInv_nonneg (m : ℕ) (d y : ℕ → ℝ) : ∀ t k, 0 ≤ preInv m d y t k := by
  intro t
  induction t with
  | zero => intro k; simp [preInv]
  | succ t ih =>
    intro k
    simp only [preInv, ageStock]
    split_ifs
    · unfold leftover
      refine le_min ?_ (le_max_left _ _)
      unfold postOrder
      split_ifs
      · exact add_nonneg (ih _) (le_max_left _ _)
      · exact ih _
    · exact le_rfl

lemma ra_postInv_nonneg (m : ℕ) (d y : ℕ → ℝ) (t k : ℕ) : 0 ≤ postInv m d y t k := by
  unfold postInv postOrder
  split_ifs
  · exact add_nonneg (ra_preInv_nonneg m d y t k) (le_max_left _ _)
  · exact ra_preInv_nonneg m d y t k

lemma ra_expiry_nonneg (m : ℕ) (d y : ℕ → ℝ) (t : ℕ) : 0 ≤ expiry m d y t := by
  unfold expiry leftover
  exact le_min (ra_postInv_nonneg m d y t 0) (le_max_left _ _)

lemma ra_stock_nonneg (m : ℕ) (d y : ℕ → ℝ) (t : ℕ) : 0 ≤ stockAfterOrder m d y t :=
  Finset.sum_nonneg (fun k _ => ra_postInv_nonneg m d y t k)

lemma ra_sum_postOrder (m : ℕ) (hm : 1 ≤ m) (x : ℕ → ℝ) (r : ℝ) :
    ∑ k ∈ Finset.range m, postOrder m x r k = max (∑ k ∈ Finset.range m, x k) r := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have h1 : ∀ k ∈ Finset.range m', postOrder (m' + 1) x r k = x k := by
    intro k hk
    have := Finset.mem_range.1 hk
    unfold postOrder
    rw [if_neg (by omega)]
  have h2 : postOrder (m' + 1) x r m' = x m' + max 0 (r - ∑ j ∈ Finset.range (m' + 1), x j) := by
    unfold postOrder
    rw [if_pos (by omega)]
  rw [Finset.sum_range_succ, Finset.sum_congr rfl h1, h2]
  set T := ∑ j ∈ Finset.range (m' + 1), x j with hT
  have hT' : T = ∑ k ∈ Finset.range m', x k + x m' := Finset.sum_range_succ _ _
  rcases le_total r T with h | h
  · rw [max_eq_left (by linarith : r - T ≤ 0), max_eq_left h]
    linarith
  · rw [max_eq_right (by linarith : 0 ≤ r - T), max_eq_right h]
    linarith

lemma ra_sum_age (m : ℕ) (hm : 1 ≤ m) (v : ℕ → ℝ) (hv : ∀ k, 0 ≤ v k) (d : ℝ) :
    ∑ k ∈ Finset.range m, ageStock m v d k ≤ ∑ k ∈ Finset.range m, v k := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have hlast : ageStock (m' + 1) v d m' = 0 := by
    unfold ageStock; rw [if_neg (by omega)]
  have hle : ∀ k ∈ Finset.range m', ageStock (m' + 1) v d k ≤ v (k + 1) := by
    intro k hk
    have := Finset.mem_range.1 hk
    unfold ageStock
    rw [if_pos (by omega)]
    exact min_le_left _ _
  rw [hlast, add_zero]
  have := Finset.sum_le_sum hle
  linarith [hv 0]

/-- Stock after ordering is `max I_t y_t`. -/
lemma ra_stock_eq (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (t : ℕ) :
    stockAfterOrder m d y t = max (∑ k ∈ Finset.range m, preInv m d y t k) (y t) :=
  ra_sum_postOrder m hm _ _

/-- With targets at most `z`, the on-hand inventory stays at most `max 0 z`. -/
lemma ra_onhand_le (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (z : ℝ) (hy : ∀ t, y t ≤ z) (t : ℕ) :
    ∑ k ∈ Finset.range m, preInv m d y t k ≤ max 0 z := by
  induction t with
  | zero => simp [preInv]
  | succ t ih =>
    simp only [preInv]
    refine (ra_sum_age m hm _ (fun k => ra_postInv_nonneg m d y t k) (d t)).trans ?_
    show ∑ k ∈ Finset.range m, postOrder m (preInv m d y t) (y t) k ≤ max 0 z
    rw [ra_sum_postOrder m hm]
    exact max_le ih ((hy t).trans (le_max_right _ _))

/-- Under targets at most `z ≥ 0`, the stock after ordering lies in `[y_t, z]`. -/
lemma ra_stock_bounds (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (z : ℝ) (hz : 0 ≤ z)
    (hy : ∀ t, y t ≤ z) (t : ℕ) :
    y t ≤ stockAfterOrder m d y t ∧ stockAfterOrder m d y t ≤ z := by
  rw [ra_stock_eq m hm]
  have := ra_onhand_le m hm d y z hy t
  rw [max_eq_right hz] at this
  exact ⟨le_max_right _ _, max_le this (hy t)⟩

/-! ## Requesting the stock after ordering reproduces the dynamics -/

lemma ra_postOrder_max (m : ℕ) (x : ℕ → ℝ) (r : ℝ) :
    postOrder m x (max (∑ j ∈ Finset.range m, x j) r) = postOrder m x r := by
  funext k
  unfold postOrder
  split_ifs
  · congr 1
    rcases le_total (∑ j ∈ Finset.range m, x j) r with h | h
    · rw [max_eq_right h]
    · rw [max_eq_left h, sub_self, max_eq_left le_rfl, max_eq_left (by linarith)]
  · rfl

lemma ra_preInv_Y (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) :
    ∀ t, preInv m d (fun k => stockAfterOrder m d y k) t = preInv m d y t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [preInv]
    rw [ih, ra_stock_eq m hm d y t, ra_postOrder_max]

lemma ra_postInv_Y (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (t : ℕ) :
    postInv m d (fun k => stockAfterOrder m d y k) t = postInv m d y t := by
  simp only [postInv]
  rw [ra_preInv_Y m hm d y t, ra_stock_eq m hm d y t, ra_postOrder_max]

lemma ra_expiry_Y (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (t : ℕ) :
    expiry m d (fun k => stockAfterOrder m d y k) t = expiry m d y t := by
  show leftover (postInv m d (fun k => stockAfterOrder m d y k) t) (d t) 0 =
    leftover (postInv m d y t) (d t) 0
  rw [ra_postInv_Y m hm d y t]

/-- Pathwise: capping the stock requests at `z` does not raise the total expiry. -/
lemma ra_expiry_cap (m : ℕ) (hm : 1 ≤ m) (d y y' : ℕ → ℝ) (hd : ∀ t, 0 ≤ d t)
    (hy'0 : ∀ t, 0 ≤ y' t) (hy' : ∀ t, y' t ≤ stockAfterOrder m d y t) (n : ℕ) :
    ∑ t ∈ Finset.range n, expiry m d y' t ≤ ∑ t ∈ Finset.range n, expiry m d y t := by
  have hY0 : ∀ t, 0 ≤ (fun k => stockAfterOrder m d y k) t := fun t => ra_stock_nonneg m d y t
  rw [fifo_expiry_eq_packing m hm d y' hd hy'0 n]
  have e : ∑ t ∈ Finset.range n, expiry m d y t =
      ∑ t ∈ Finset.range n, expiry m d (fun k => stockAfterOrder m d y k) t :=
    Finset.sum_congr rfl (fun t _ => (ra_expiry_Y m hm d y t).symm)
  rw [e, fifo_expiry_eq_packing m hm d _ hd hY0 n]
  exact ((packing_recursion m hm d).2.2 n).2 (fun t => hy' t)

/-! ## Demand environments and measurability -/

lemma ra_D_meas {μ : Measure ℝ} (S : DemandEnv μ) (t : ℕ) : Measurable (S.D t) :=
  (S.meas t).mono (S.𝓕.le (t + 1)) le_rfl

lemma ra_demand_nonneg {μ : Measure ℝ} (hμ : μ (Set.Iio 0) = 0) (S : DemandEnv μ) :
    ∀ᵐ ω ∂S.P, ∀ t, 0 ≤ S.D t ω := by
  rw [ae_all_iff]
  intro t
  have h1 : S.P (S.D t ⁻¹' Set.Iio 0) = 0 := by
    have := Measure.map_apply (μ := S.P) (ra_D_meas S t) (measurableSet_Iio (a := (0 : ℝ)))
    rw [S.law t, hμ] at this
    exact this.symm
  rw [ae_iff]
  have hset : {ω | ¬ 0 ≤ S.D t ω} = S.D t ⁻¹' Set.Iio 0 := by
    ext ω; simp
  rw [hset]; exact h1

lemma ra_postOrder_meas (m k : ℕ) :
    Measurable (fun z : (ℕ → ℝ) × ℝ => postOrder m z.1 z.2 k) := by
  unfold postOrder
  by_cases hk : k = m - 1
  · simp only [if_pos hk]
    exact ((measurable_pi_apply k).comp measurable_fst).add (measurable_const.max
      (measurable_snd.sub (Finset.measurable_sum _
        (fun j _ => (measurable_pi_apply j).comp measurable_fst))))
  · simp only [if_neg hk]
    exact (measurable_pi_apply k).comp measurable_fst

lemma ra_leftover_meas (k : ℕ) :
    Measurable (fun z : (ℕ → ℝ) × ℝ => leftover z.1 z.2 k) := by
  unfold leftover
  exact ((measurable_pi_apply k).comp measurable_fst).min (measurable_const.max
    ((Finset.measurable_sum _ (fun j _ => (measurable_pi_apply j).comp measurable_fst)).sub
      measurable_snd))

lemma ra_age_meas (m : ℕ) :
    Measurable (fun z : (ℕ → ℝ) × ℝ × ℝ => ageStock m (postOrder m z.1 z.2.1) z.2.2) := by
  have hpo : Measurable (fun z : (ℕ → ℝ) × ℝ × ℝ => postOrder m z.1 z.2.1) :=
    measurable_pi_lambda _ (fun j => (ra_postOrder_meas m j).comp
      (measurable_fst.prodMk measurable_snd.fst))
  refine measurable_pi_lambda _ (fun k => ?_)
  simp only [ageStock]
  split_ifs
  · exact (ra_leftover_meas (k + 1)).comp (hpo.prodMk measurable_snd.snd)
  · exact measurable_const

lemma ra_preInv_meas {μ : Measure ℝ} (T : DemandEnv μ) (π : Policy T) (m : ℕ) (t : ℕ) :
    Measurable[T.𝓕 t] (fun ω => preInv m (fun k => T.D k ω) (fun k => π.y k ω) t) := by
  induction t with
  | zero => simp only [preInv]; exact measurable_const
  | succ t ih =>
    simp only [preInv]
    have h1 : Measurable[T.𝓕 (t + 1)]
        (fun ω => preInv m (fun k => T.D k ω) (fun k => π.y k ω) t) :=
      ih.mono (T.𝓕.mono (Nat.le_succ t)) le_rfl
    have h2 : Measurable[T.𝓕 (t + 1)] (π.y t) :=
      (π.adapted t).mono (T.𝓕.mono (Nat.le_succ t)) le_rfl
    exact (ra_age_meas m).comp (h1.prodMk (h2.prodMk (T.meas t)))

lemma ra_Y_meas {μ : Measure ℝ} (T : DemandEnv μ) (π : Policy T) (m i : ℕ) :
    Measurable[T.𝓕 i]
      (fun ω => stockAfterOrder m (fun k => T.D k ω) (fun k => π.y k ω) i) := by
  show Measurable[T.𝓕 i] (fun ω => ∑ k ∈ Finset.range m,
    postOrder m (preInv m (fun k => T.D k ω) (fun k => π.y k ω) i) (π.y i ω) k)
  exact (Finset.measurable_sum _ (fun k _ => ra_postOrder_meas m k)).comp
    ((ra_preInv_meas T π m i).prodMk (π.adapted i))

/-! ## The one-period cost `g` -/

lemma ra_int_mis (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ)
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

/-- Right subgradient of `g` at `s`: `g(y) ≥ g(s) + (y - s)((p + h) F(s) - p)` for all `y`. -/
lemma ra_g_sub (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ)
    (h p : ℝ) (hh : 0 ≤ h) (hp : 0 ≤ p) (s y : ℝ) :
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
    integral_mono (((ra_int_mis μ hint h p s).add hI).sub (integrable_const ((y - s) * p)))
      (ra_int_mis μ hint h p y) hpt
  rw [integral_sub, integral_add (ra_int_mis μ hint h p s) hI,
    integral_indicator_const _ measurableSet_Iic, integral_const, probReal_univ, smul_eq_mul,
    smul_eq_mul, one_mul, measureReal_def] at hmono
  · linarith
  · exact (ra_int_mis μ hint h p s).add hI
  · exact integrable_const _

/-- Left subgradient of `g` at `s`. -/
lemma ra_g_left (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ)
    (h p : ℝ) (hh : 0 ≤ h) (hp : 0 ≤ p) (s y : ℝ) :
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
    integral_mono (((ra_int_mis μ hint h p s).add hI).sub (integrable_const ((y - s) * p)))
      (ra_int_mis μ hint h p y) hpt
  rw [integral_sub, integral_add (ra_int_mis μ hint h p s) hI,
    integral_indicator_const _ measurableSet_Iio, integral_const, probReal_univ, smul_eq_mul,
    smul_eq_mul, one_mul, measureReal_def] at hmono
  · linarith
  · exact (ra_int_mis μ hint h p s).add hI
  · exact integrable_const _

/-- The newsvendor target meets the critical fractile: `p / (p + h) ≤ F(z*)`. -/
lemma ra_cdf_ge (μ : Measure ℝ) [IsProbabilityMeasure μ] (h p : ℝ) (hh : 0 < h)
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

/-- `μ(D < z*) ≤ p / (p + h)`. -/
lemma ra_Iio_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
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

/-- `g` is nonincreasing below the newsvendor target. -/
lemma ra_mis_anti (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (h p : ℝ) (hh : 0 < h) (hp : 0 < p) (y y' : ℝ) (hyy : y ≤ y')
    (hy' : y' ≤ nvTarget μ h p) : mismatch μ h p y' ≤ mismatch μ h p y := by
  have h1 := ra_g_left μ hint h p hh.le hp.le y' y
  have h2 : (μ (Set.Iio y')).toReal ≤ (μ (Set.Iio (nvTarget μ h p))).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.Iio_subset_Iio hy'))
  have h3 := ra_Iio_le μ hμ h p hh hp
  have h4 : (p + h) * (μ (Set.Iio y')).toReal - p ≤ 0 := by
    have e : (p + h) * (p / (p + h)) = p := by field_simp
    have := mul_le_mul_of_nonneg_left (h2.trans h3) (by linarith : (0 : ℝ) ≤ p + h)
    linarith
  have h5 := mul_nonneg_of_nonpos_of_nonpos (by linarith : y - y' ≤ 0) h4
  linarith

/-- `g` is at least `g(z*)` above `z*`. -/
lemma ra_mis_above (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ)
    (h p : ℝ) (hh : 0 < h) (hp : 0 < p) (y : ℝ) (hy : nvTarget μ h p ≤ y) :
    mismatch μ h p (nvTarget μ h p) ≤ mismatch μ h p y := by
  have h1 := ra_g_sub μ hint h p hh.le hp.le (nvTarget μ h p) y
  have hF := ra_cdf_ge μ h p hh hp
  have h4 : 0 ≤ (p + h) * (μ (Set.Iic (nvTarget μ h p))).toReal - p := by
    have e : (p + h) * (p / (p + h)) = p := by field_simp
    have := mul_le_mul_of_nonneg_left hF (by linarith : (0 : ℝ) ≤ p + h)
    linarith
  have h5 := mul_nonneg (by linarith : (0 : ℝ) ≤ y - nvTarget μ h p) h4
  linarith

/-- Capping: if the capped stock lies in `[min(Y, z*), z*]`, its cost `g` is at most `g(Y)`. -/
lemma ra_g_cap (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (h p : ℝ) (hh : 0 < h) (hp : 0 < p) (Y Y' : ℝ)
    (hlo : min Y (nvTarget μ h p) ≤ Y') (hhi : Y' ≤ nvTarget μ h p) :
    mismatch μ h p Y' ≤ mismatch μ h p Y := by
  rcases le_total Y (nvTarget μ h p) with hY | hY
  · rw [min_eq_left hY] at hlo
    exact ra_mis_anti μ hμ hint h p hh hp Y Y' hlo hhi
  · rw [min_eq_right hY] at hlo
    have e : Y' = nvTarget μ h p := le_antisymm hhi hlo
    rw [e]
    exact ra_mis_above μ hint h p hh hp Y hY

/-! ## Freezing the demand of a period -/

lemma ra_freeze {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {V : Ω → β} (hX : Measurable X)
    (hV : Measurable V) (hind : IndepFun X V P) (F : α × β → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ ω, F (X ω, V ω) ∂P = ∫⁻ ω, ∫⁻ v, F (X ω, v) ∂(P.map V) ∂P := by
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hV.aemeasurable).1 hind
  calc ∫⁻ ω, F (X ω, V ω) ∂P = ∫⁻ z, F z ∂(P.map (fun ω => (X ω, V ω))) :=
        (lintegral_map hF (hX.prodMk hV)).symm
    _ = ∫⁻ z, F z ∂((P.map X).prod (P.map V)) := by rw [hmap]
    _ = ∫⁻ x, ∫⁻ v, F (x, v) ∂(P.map V) ∂(P.map X) := lintegral_prod _ hF.aemeasurable
    _ = ∫⁻ ω, ∫⁻ v, F (X ω, v) ∂(P.map V) ∂P := lintegral_map hF.lintegral_prod_right' hX

/-- `E[h (Y - D_t)⁺ + p (D_t - Y)⁺] = E g(Y)` for `𝓕_t`-measurable `Y`. -/
lemma ra_freezeHS (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ) (h p : ℝ)
    (hh : 0 ≤ h) (hp : 0 ≤ p) (S : DemandEnv μ) (t : ℕ) (Y : S.Ω → ℝ)
    (hY : Measurable[S.𝓕 t] Y) :
    ∫⁻ ω, ENNReal.ofReal (h * max 0 (Y ω - S.D t ω) + p * max 0 (S.D t ω - Y ω)) ∂S.P
      = ∫⁻ ω, ENNReal.ofReal (mismatch μ h p (Y ω)) ∂S.P := by
  have hYm : Measurable Y := hY.mono (S.𝓕.le t) le_rfl
  have hind : IndepFun Y (S.D t) S.P := by
    have h1 : Indep (MeasurableSpace.comap (S.D t) inferInstance)
        (MeasurableSpace.comap Y inferInstance) S.P :=
      indep_of_indep_of_le_right (S.indep t) hY.comap_le
    exact ((IndepFun_iff_Indep _ _ _).2 h1).symm
  have hF : Measurable (fun z : ℝ × ℝ =>
      ENNReal.ofReal (h * max 0 (z.1 - z.2) + p * max 0 (z.2 - z.1))) :=
    ENNReal.measurable_ofReal.comp ((measurable_const.mul (measurable_const.max
      (measurable_fst.sub measurable_snd))).add (measurable_const.mul (measurable_const.max
      (measurable_snd.sub measurable_fst))))
  have hfr := ra_freeze hYm (ra_D_meas S t) hind _ hF
  rw [S.law t] at hfr
  have hinner : ∀ y : ℝ, ∫⁻ v, ENNReal.ofReal (h * max 0 (y - v) + p * max 0 (v - y)) ∂μ
      = ENNReal.ofReal (mismatch μ h p y) := by
    intro y
    unfold mismatch
    rw [ofReal_integral_eq_lintegral_ofReal (ra_int_mis μ hint h p y)
      (Eventually.of_forall (fun v => add_nonneg (mul_nonneg hh (le_max_left _ _))
        (mul_nonneg hp (le_max_left _ _))))]
  simp only at hfr
  rw [hfr]
  simp_rw [hinner]

/-! ## Summing over periods -/

lemma ra_sum_lintegral_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f : ℕ → Ω → ℝ≥0∞) (n : ℕ) :
    ∑ i ∈ Finset.range n, ∫⁻ ω, f i ω ∂P ≤ ∫⁻ ω, ∑ i ∈ Finset.range n, f i ω ∂P := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    exact (add_le_add ih le_rfl).trans (le_lintegral_add _ _)

/-- Splitting `∑ ofReal (a_t + w e_t)` into its two parts. -/
lemma ra_split (n : ℕ) (a e : ℕ → ℝ) (w : ℝ) (hw : 0 ≤ w) (ha : ∀ t, 0 ≤ a t)
    (he : ∀ t, 0 ≤ e t) :
    ∑ t ∈ Finset.range n, ENNReal.ofReal (a t + w * e t)
      = ∑ t ∈ Finset.range n, ENNReal.ofReal (a t) +
        ENNReal.ofReal (w * ∑ t ∈ Finset.range n, e t) := by
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun t _ => mul_nonneg hw (he t)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun t _ => ENNReal.ofReal_add (ha t) (mul_nonneg hw (he t)))

/-! ## The capped policy -/

/-- The policy that requests `min(Y_t, z)`, with `Y_t` the stock after ordering of `π`. -/
noncomputable def ra_capPol {μ : Measure ℝ} (S : DemandEnv μ) (m : ℕ) (π : Policy S) (z : ℝ) :
    Policy S where
  y := fun t ω => min (stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) t) z
  adapted := fun t => (ra_Y_meas S π m t).min measurable_const

/-- Average cost of the capped policy is at most that of the original policy. -/
lemma ra_cap_cost (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) (S : DemandEnv μ) (π : Policy S) :
    avgCost S m h p w (ra_capPol S m π (nvTarget μ h p)).y ≤ avgCost S m h p w π.y := by
  set z := nvTarget μ h p with hzdef
  have hz0 : 0 ≤ z := Real.sInf_nonneg (fun y hy => hy.1)
  set π' := ra_capPol S m π z with hπ'
  have hy'def : ∀ t ω, π'.y t ω =
      min (stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) t) z := fun t ω => rfl
  have hy'z : ∀ t ω, π'.y t ω ≤ z := fun t ω => by rw [hy'def]; exact min_le_right _ _
  have hy'0 : ∀ t ω, 0 ≤ π'.y t ω := fun t ω => by
    rw [hy'def]; exact le_min (ra_stock_nonneg m _ _ t) hz0
  -- the holding and lost-sales parts
  set A' : ℕ → S.Ω → ℝ := fun t ω =>
    h * max 0 (stockAfterOrder m (fun k => S.D k ω) (fun k => π'.y k ω) t - S.D t ω) +
      p * max 0 (S.D t ω - stockAfterOrder m (fun k => S.D k ω) (fun k => π'.y k ω) t)
    with hA'
  set A : ℕ → S.Ω → ℝ := fun t ω =>
    h * max 0 (stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) t - S.D t ω) +
      p * max 0 (S.D t ω - stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) t)
    with hA
  have hA'0 : ∀ t ω, 0 ≤ A' t ω := fun t ω =>
    add_nonneg (mul_nonneg hh.le (le_max_left _ _)) (mul_nonneg hp.le (le_max_left _ _))
  have hA0 : ∀ t ω, 0 ≤ A t ω := fun t ω =>
    add_nonneg (mul_nonneg hh.le (le_max_left _ _)) (mul_nonneg hp.le (le_max_left _ _))
  have hA'm : ∀ t, Measurable (fun ω => ENNReal.ofReal (A' t ω)) := by
    intro t
    have hYm := (ra_Y_meas S π' m t).mono (S.𝓕.le t) le_rfl
    exact ENNReal.measurable_ofReal.comp ((measurable_const.mul (measurable_const.max
      (hYm.sub (ra_D_meas S t)))).add (measurable_const.mul (measurable_const.max
      ((ra_D_meas S t).sub hYm))))
  -- one period of holding and lost-sales cost
  have hper : ∀ t, ∫⁻ ω, ENNReal.ofReal (A' t ω) ∂S.P ≤ ∫⁻ ω, ENNReal.ofReal (A t ω) ∂S.P := by
    intro t
    simp only [hA', hA]
    rw [ra_freezeHS μ hint h p hh.le hp.le S t _ (ra_Y_meas S π' m t),
      ra_freezeHS μ hint h p hh.le hp.le S t _ (ra_Y_meas S π m t)]
    refine lintegral_mono (fun ω => ENNReal.ofReal_le_ofReal ?_)
    have hb := ra_stock_bounds m hm (fun k => S.D k ω) (fun k => π'.y k ω) z hz0
      (fun t => hy'z t ω) t
    refine ra_g_cap μ hμ hint h p hh hp _ _ ?_ hb.2
    have := hb.1
    rw [hy'def] at this
    exact this
  -- expiry, pathwise
  have hexp : ∀ n, ∀ᵐ ω ∂S.P,
      ENNReal.ofReal (w * ∑ t ∈ Finset.range n,
          expiry m (fun k => S.D k ω) (fun k => π'.y k ω) t)
        ≤ ENNReal.ofReal (w * ∑ t ∈ Finset.range n,
          expiry m (fun k => S.D k ω) (fun k => π.y k ω) t) := by
    intro n
    filter_upwards [ra_demand_nonneg hμ S] with ω hω
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hw)
    exact ra_expiry_cap m hm (fun k => S.D k ω) (fun k => π.y k ω) (fun k => π'.y k ω) hω
      (fun t => hy'0 t ω) (fun t => by rw [hy'def]; exact min_le_left _ _) n
  have key : ∀ n : ℕ, ∫⁻ ω, ∑ t ∈ Finset.range n, ENNReal.ofReal (periodCost m h p w
        (fun k => S.D k ω) (fun k => π'.y k ω) t) ∂S.P
      ≤ ∫⁻ ω, ∑ t ∈ Finset.range n, ENNReal.ofReal (periodCost m h p w
        (fun k => S.D k ω) (fun k => π.y k ω) t) ∂S.P := by
    intro n
    have e' : ∀ ω, ∑ t ∈ Finset.range n, ENNReal.ofReal (periodCost m h p w
        (fun k => S.D k ω) (fun k => π'.y k ω) t)
        = ∑ t ∈ Finset.range n, ENNReal.ofReal (A' t ω) + ENNReal.ofReal (w *
          ∑ t ∈ Finset.range n, expiry m (fun k => S.D k ω) (fun k => π'.y k ω) t) :=
      fun ω => ra_split n (fun t => A' t ω)
        (fun t => expiry m (fun k => S.D k ω) (fun k => π'.y k ω) t) w hw (fun t => hA'0 t ω)
        (fun t => ra_expiry_nonneg m _ _ t)
    have e : ∀ ω, ∑ t ∈ Finset.range n, ENNReal.ofReal (periodCost m h p w
        (fun k => S.D k ω) (fun k => π.y k ω) t)
        = ∑ t ∈ Finset.range n, ENNReal.ofReal (A t ω) + ENNReal.ofReal (w *
          ∑ t ∈ Finset.range n, expiry m (fun k => S.D k ω) (fun k => π.y k ω) t) :=
      fun ω => ra_split n (fun t => A t ω)
        (fun t => expiry m (fun k => S.D k ω) (fun k => π.y k ω) t) w hw (fun t => hA0 t ω)
        (fun t => ra_expiry_nonneg m _ _ t)
    rw [lintegral_congr e', lintegral_congr e,
      lintegral_add_left (Finset.measurable_sum _ (fun t _ => hA'm t)),
      lintegral_finsetSum _ (fun t _ => hA'm t)]
    calc ∑ t ∈ Finset.range n, ∫⁻ ω, ENNReal.ofReal (A' t ω) ∂S.P
          + ∫⁻ ω, ENNReal.ofReal (w * ∑ t ∈ Finset.range n,
            expiry m (fun k => S.D k ω) (fun k => π'.y k ω) t) ∂S.P
        ≤ ∑ t ∈ Finset.range n, ∫⁻ ω, ENNReal.ofReal (A t ω) ∂S.P
          + ∫⁻ ω, ENNReal.ofReal (w * ∑ t ∈ Finset.range n,
            expiry m (fun k => S.D k ω) (fun k => π.y k ω) t) ∂S.P :=
          add_le_add (Finset.sum_le_sum (fun t _ => hper t)) (lintegral_mono_ae (hexp n))
      _ ≤ ∫⁻ ω, ∑ t ∈ Finset.range n, ENNReal.ofReal (A t ω) ∂S.P
          + ∫⁻ ω, ENNReal.ofReal (w * ∑ t ∈ Finset.range n,
            expiry m (fun k => S.D k ω) (fun k => π.y k ω) t) ∂S.P :=
          add_le_add (ra_sum_lintegral_le S.P (fun t ω => ENNReal.ofReal (A t ω)) n) le_rfl
      _ ≤ _ := le_lintegral_add _ _
  unfold avgCost
  refine limsup_le_limsup (Eventually.of_forall (fun n => ?_)) (by isBoundedDefault)
    (by isBoundedDefault)
  exact mul_le_mul_right (key n) _

/-! ## The cost of a constant target does not depend on the environment -/

theorem ra_box {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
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

theorem ra_law_pi {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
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
  rw [hpre, (ra_box P μ F hFmono D hDF hFle hind hlaw A hA L).2,
    ← Fin.prod_univ_eq_prod_range (fun i => μ (A i)) L]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  simp only [hA_def, dif_pos i.isLt]

/-- Extension of a block `v : Fin n → ℝ` by zeros. -/
noncomputable def ra_ext (n : ℕ) (v : Fin n → ℝ) (k : ℕ) : ℝ :=
  if h : k < n then v ⟨k, h⟩ else 0

lemma ra_ext_meas (n k : ℕ) : Measurable (fun v : Fin n → ℝ => ra_ext n v k) := by
  by_cases h : k < n
  · simp only [ra_ext, dif_pos h]; exact measurable_pi_apply _
  · simp only [ra_ext, dif_neg h]; exact measurable_const

lemma ra_pk_meas {Ω : Type*} [MeasurableSpace Ω] (m : ℕ) (hm : 1 ≤ m)
    (D : ℕ → Ω → ℝ) (σ : ℝ) (n : ℕ) (hD : ∀ k < n, Measurable (D k)) :
    Measurable (fun ω => packing m n (fun k => D k ω) (fun _ => σ)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n m with hn | hn
    · have e : (fun ω => packing m n (fun k => D k ω) (fun _ => σ)) = fun _ => 0 := by
        funext ω; exact (packing_recursion m hm _).1 _ n hn
      rw [e]; exact measurable_const
    · have e : (fun ω => packing m n (fun k => D k ω) (fun _ => σ)) = fun ω =>
          max (packing m (n - 1) (fun k => D k ω) (fun _ => σ))
            (packing m (n - m) (fun k => D k ω) (fun _ => σ) +
              (σ - ∑ j ∈ Finset.range m, D (n - m + j) ω)) := by
        funext ω; rw [(packing_recursion m hm _).2.1 _ n hn]; rfl
      rw [e]
      refine (ih _ (by omega) (fun k hk => hD k (by omega))).max
        ((ih _ (by omega) (fun k hk => hD k (by omega))).add
          (measurable_const.sub (Finset.measurable_sum _ (fun j hj => hD _ ?_))))
      rw [Finset.mem_range] at hj
      omega

/-- `P_n` depends only on the first `n` demands. -/
lemma ra_pack_congr_d (m n : ℕ) (d d' y : ℕ → ℝ) (hdd : ∀ k < n, d k = d' k) :
    packing m n d y = packing m n d' y := by
  unfold packing
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨J, hJ, rfl⟩
    refine ⟨J, hJ, Finset.sum_congr rfl (fun i hi => ?_)⟩
    unfold windowSurplus
    congr 1
    exact Finset.sum_congr rfl (fun j hj => hdd _
      (by have := hJ.1 i hi; have := Finset.mem_range.1 hj; omega))
  · rintro ⟨J, hJ, rfl⟩
    refine ⟨J, hJ, Finset.sum_congr rfl (fun i hi => ?_)⟩
    unfold windowSurplus
    congr 1
    exact Finset.sum_congr rfl (fun j hj => (hdd _
      (by have := hJ.1 i hi; have := Finset.mem_range.1 hj; omega)).symm)

/-- `E P_n(s)` is an integral against `μ^n`, the same in every environment. -/
lemma ra_E_pack {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) (m : ℕ) (hm : 1 ≤ m)
    (n : ℕ) (s : ℝ) :
    ∫ ω, packing m n (fun k => S.D k ω) (fun _ => s) ∂S.P =
      ∫ x, packing m n (fun k => ra_ext n x k) (fun _ => s) ∂(Measure.pi (fun _ : Fin n => μ)) := by
  have hV : Measurable (fun ω (i : Fin n) => S.D i ω) :=
    measurable_pi_lambda _ (fun i => ra_D_meas S i)
  have hF : Measurable (fun x : Fin n → ℝ => packing m n (fun k => ra_ext n x k) (fun _ => s)) :=
    ra_pk_meas m hm (fun k x => ra_ext n x k) s n (fun k _ => ra_ext_meas n k)
  rw [← ra_law_pi S.P μ (fun n => S.𝓕 n) (fun a b hab => S.𝓕.mono hab) S.D S.meas
    (fun n => S.𝓕.le n) S.indep S.law n, integral_map hV.aemeasurable hF.aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall (fun ω => ?_))
  exact ra_pack_congr_d m n _ _ _ (fun k hk => by simp [ra_ext, hk])

/-- The cost of a constant target `s ≥ 0` is the same in every environment. -/
lemma ra_avg_env {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) (S S' : DemandEnv μ) (s : ℝ) (hs : 0 ≤ s) :
    avgCost S' m h p w (fun _ _ => s) = avgCost S m h p w (fun _ _ => s) := by
  obtain ⟨W1, hT1, hC1⟩ := base_stock_average_cost μ hμ hint m hm h p w hh hp hw S s hs
  obtain ⟨W2, hT2, hC2⟩ := base_stock_average_cost μ hμ hint m hm h p w hh hp hw S' s hs
  have e : ∀ n : ℕ, (∫ ω, packing m n (fun k => S'.D k ω) (fun _ => s) ∂S'.P) / n =
      (∫ ω, packing m n (fun k => S.D k ω) (fun _ => s) ∂S.P) / n := by
    intro n; rw [ra_E_pack S' m hm n s, ra_E_pack S m hm n s]
  simp only [e] at hT2
  rw [hC1, hC2, tendsto_nhds_unique hT2 hT1]

/-! ## Targets below zero act as zero -/

lemma ra_postOrder_neg (m : ℕ) (x : ℕ → ℝ) (hx : 0 ≤ ∑ j ∈ Finset.range m, x j) (s : ℝ)
    (hs : s ≤ 0) : postOrder m x s = postOrder m x 0 := by
  funext k
  unfold postOrder
  split_ifs
  · rw [max_eq_left (by linarith), max_eq_left (by linarith)]
  · rfl

lemma ra_preInv_neg (m : ℕ) (d : ℕ → ℝ) (s : ℝ) (hs : s ≤ 0) :
    ∀ t, preInv m d (fun _ => s) t = preInv m d (fun _ => 0) t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [preInv]
    rw [ih, ra_postOrder_neg m _ (Finset.sum_nonneg (fun j _ => ra_preInv_nonneg m d _ t j)) s hs]

lemma ra_cost_neg (m : ℕ) (h p w s : ℝ) (hs : s ≤ 0) (d : ℕ → ℝ) (t : ℕ) :
    periodCost m h p w d (fun _ => s) t = periodCost m h p w d (fun _ => 0) t := by
  have hpost : postInv m d (fun _ => s) t = postInv m d (fun _ => 0) t := by
    simp only [postInv]
    rw [ra_preInv_neg m d s hs t,
      ra_postOrder_neg m _ (Finset.sum_nonneg (fun j _ => ra_preInv_nonneg m d _ t j)) s hs]
  simp only [periodCost, stockAfterOrder, expiry, hpost]

lemma ra_avg_neg {μ : Measure ℝ} (S : DemandEnv μ) (m : ℕ) (h p w s : ℝ) (hs : s ≤ 0) :
    avgCost S m h p w (fun _ _ => s) = avgCost S m h p w (fun _ _ => 0) := by
  unfold avgCost
  simp only [ra_cost_neg m h p w s hs]

/-! ## The expiry rate and the continuity of the cost of a constant target -/

noncomputable def ra_W {μ : Measure ℝ} (S : DemandEnv μ) (m : ℕ) (σ : ℝ) : ℝ :=
  limUnder atTop (fun n : ℕ => (∫ ω, packing m n (fun k => S.D k ω) (fun _ => σ) ∂S.P) / n)

lemma ra_W_spec {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) (S : DemandEnv μ) (σ : ℝ) (hσ : 0 ≤ σ) :
    Tendsto (fun n : ℕ => (∫ ω, packing m n (fun k => S.D k ω) (fun _ => σ) ∂S.P) / n)
        atTop (𝓝 (ra_W S m σ)) ∧
      avgCost S m h p w (fun _ _ => σ) = ENNReal.ofReal (mismatch μ h p σ + w * ra_W S m σ) := by
  obtain ⟨W, hWl, hWc⟩ := base_stock_average_cost μ hμ hint m hm h p w hh hp hw S σ hσ
  have e : ra_W S m σ = W := hWl.limUnder_eq
  rw [e]
  exact ⟨hWl, hWc⟩

lemma ra_W_lip {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) (S : DemandEnv μ) (s t : ℝ) :
    |ra_W S m (max s 0) - ra_W S m (max t 0)| ≤ 1 * |s - t| := by
  obtain ⟨hmono, -, hL⟩ := expiry_rate_shape μ hμ hint m hm S (ra_W S m)
    (fun σ hσ => (ra_W_spec hμ hint m hm h p w hh hp hw S σ hσ).1)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmax : |max s 0 - max t 0| ≤ |s - t| := abs_max_sub_max_le_abs s t 0
  have key : ∀ a b : ℝ, 0 ≤ a → a ≤ b → |ra_W S m a - ra_W S m b| ≤ b - a := by
    intro a b ha hab
    have h1 := hL a b ha hab
    have h2 := hmono (Set.mem_Ici.2 ha) (Set.mem_Ici.2 (ha.trans hab)) hab
    have h3 : (b - a) / m ≤ b - a := div_le_self (by linarith) hm1
    rw [abs_of_nonpos (by linarith)]
    linarith
  have key2 : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → |ra_W S m a - ra_W S m b| ≤ |a - b| := by
    intro a b ha hb
    rcases le_total a b with hab | hab
    · have := key a b ha hab
      rw [abs_of_nonpos (by linarith : a - b ≤ 0)]
      linarith
    · have := key b a hb hab
      rw [abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ a - b)]
      linarith
  have := key2 (max s 0) (max t 0) (le_max_right _ _) (le_max_right _ _)
  linarith

lemma ra_cont_of_lip (f : ℝ → ℝ) (K : ℝ) (hf : ∀ s t, |f s - f t| ≤ K * |s - t|) :
    Continuous f :=
  (LipschitzWith.of_dist_le' (K := K) (fun s t => by
    simpa only [Real.dist_eq] using hf s t)).continuous

lemma ra_max0_lip (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by
  rw [max_comm 0 a, max_comm 0 b]; exact abs_max_sub_max_le_abs a b 0

lemma ra_mis_lip (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ)
    (h p : ℝ) (hh : 0 ≤ h) (hp : 0 ≤ p) (s t : ℝ) :
    |mismatch μ h p s - mismatch μ h p t| ≤ (h + p) * |s - t| := by
  unfold mismatch
  rw [← integral_sub (ra_int_mis μ hint h p s) (ra_int_mis μ hint h p t)]
  have hb : ∀ x : ℝ, |h * max 0 (s - x) + p * max 0 (x - s)
      - (h * max 0 (t - x) + p * max 0 (x - t))| ≤ (h + p) * |s - t| := by
    intro x
    have k1 := ra_max0_lip (s - x) (t - x)
    have k2 := ra_max0_lip (x - s) (x - t)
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

lemma ra_menu_le_avg (μ : Measure ℝ) (m : ℕ) (h p w : ℝ) (S : DemandEnv μ) (s : ℝ) :
    menuCost μ m h p w 1 ≤ avgCost S m h p w (fun _ _ => s) := by
  unfold menuCost
  exact iInf_le_of_le S (iInf_le_of_le {s} (iInf_le_of_le (Finset.card_singleton s).le
    (iInf_le_of_le ⟨fun _ _ => s, fun _ => measurable_const⟩
      (iInf_le_of_le (fun _ _ => Finset.mem_singleton_self s) le_rfl))))

/-- A best base stock exists in `[0, z*]`. -/
lemma ra_best (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) (S : DemandEnv μ) :
    ∃ s ∈ Set.Icc 0 (nvTarget μ h p),
      avgCost S m h p w (fun _ _ => s) = menuCost μ m h p w 1 := by
  have hz0 : 0 ≤ nvTarget μ h p := Real.sInf_nonneg (fun y hy => hy.1)
  have hC : Continuous (fun s => mismatch μ h p s + w * ra_W S m (max s 0)) :=
    (ra_cont_of_lip _ (h + p) (ra_mis_lip μ hint h p hh.le hp.le)).add
      (continuous_const.mul (ra_cont_of_lip _ 1 (ra_W_lip hμ hint m hm h p w hh hp hw S)))
  obtain ⟨s', hs'mem, hmin⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 hz0) hC.continuousOn
  have hmin' : ∀ s ∈ Set.Icc 0 (nvTarget μ h p),
      mismatch μ h p s' + w * ra_W S m (max s' 0) ≤ mismatch μ h p s + w * ra_W S m (max s 0) :=
    isMinOn_iff.mp hmin
  have hval : ∀ s, 0 ≤ s → avgCost S m h p w (fun _ _ => s) =
      ENNReal.ofReal (mismatch μ h p s + w * ra_W S m (max s 0)) := by
    intro s hs
    rw [max_eq_left hs]
    exact (ra_W_spec hμ hint m hm h p w hh hp hw S s hs).2
  obtain ⟨hWmono, -, -⟩ := expiry_rate_shape μ hμ hint m hm S (ra_W S m)
    (fun σ hσ => (ra_W_spec hμ hint m hm h p w hh hp hw S σ hσ).1)
  refine ⟨s', hs'mem, le_antisymm ?_ (ra_menu_le_avg μ m h p w S s')⟩
  unfold menuCost
  refine le_iInf (fun S' => le_iInf (fun T => le_iInf (fun hT => le_iInf (fun π =>
    le_iInf (fun hπ => ?_)))))
  have hne : Nonempty S'.Ω := by
    by_contra hcon
    rw [not_nonempty_iff] at hcon
    have h1 : S'.P Set.univ = 1 := measure_univ
    have h2 : (Set.univ : Set S'.Ω) = ∅ := Set.univ_eq_empty_iff.2 hcon
    rw [h2, measure_empty] at h1
    exact zero_ne_one h1
  obtain ⟨ω₀⟩ := hne
  have hconst : π.y = fun _ _ => π.y 0 ω₀ := by
    funext t ω
    exact Finset.card_le_one.1 hT _ (hπ t ω) _ (hπ 0 ω₀)
  rw [hconst, hval s' hs'mem.1]
  rcases lt_or_ge (π.y 0 ω₀) 0 with ha | ha
  · rw [ra_avg_neg S' m h p w _ ha.le, ra_avg_env hμ hint m hm h p w hh hp hw S S' 0 le_rfl,
      hval 0 le_rfl]
    exact ENNReal.ofReal_le_ofReal (hmin' 0 ⟨le_rfl, hz0⟩)
  · rw [ra_avg_env hμ hint m hm h p w hh hp hw S S' _ ha, hval _ ha]
    rcases le_or_gt (π.y 0 ω₀) (nvTarget μ h p) with haz | haz
    · exact ENNReal.ofReal_le_ofReal (hmin' _ ⟨ha, haz⟩)
    · apply ENNReal.ofReal_le_ofReal
      have h1 := hmin' (nvTarget μ h p) ⟨hz0, le_rfl⟩
      have h2 := ra_mis_above μ hint h p hh hp _ haz.le
      have h3 : ra_W S m (max (nvTarget μ h p) 0) ≤ ra_W S m (max (π.y 0 ω₀) 0) := by
        rw [max_eq_left hz0, max_eq_left ha]
        exact hWmono (Set.mem_Ici.2 hz0) (Set.mem_Ici.2 ha) haz.le
      have h4 := mul_le_mul_of_nonneg_left h3 hw
      linarith

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) (S : DemandEnv μ) :
    (∀ π : Policy S, ∃ π' : Policy S,
      (∀ t ω, stockAfterOrder m (fun k => S.D k ω) (fun k => π'.y k ω) t ≤ nvTarget μ h p) ∧
      avgCost S m h p w π'.y ≤ avgCost S m h p w π.y) ∧
    ∃ s ∈ Set.Icc 0 (nvTarget μ h p),
      avgCost S m h p w (fun _ _ => s) = menuCost μ m h p w 1 := by
  have hz0 : 0 ≤ nvTarget μ h p := Real.sInf_nonneg (fun y hy => hy.1)
  refine ⟨fun π => ⟨ra_capPol S m π (nvTarget μ h p), fun t ω => ?_,
    ra_cap_cost μ hμ hint m hm h p w hh hp hw S π⟩, ?_⟩
  · exact (ra_stock_bounds m hm (fun k => S.D k ω)
      (fun k => (ra_capPol S m π (nvTarget μ h p)).y k ω) _ hz0
      (fun t => min_le_right _ _) t).2
  · exact ra_best μ hμ hint m hm h p w hh hp hw S
