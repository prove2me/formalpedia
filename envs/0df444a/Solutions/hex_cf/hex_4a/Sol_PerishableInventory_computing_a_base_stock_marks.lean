-- Prove2me | solution 1 for PerishableInventory.computing_a_base_stock_marks
-- status  : ACCEPTED   (prove)
-- author  : @Ming Hu
-- created : 2026-12-13T18:53:03.016812+00:00
-- url     : https://prove2.me/submissions/3fc8bf85-1b13-424d-a29b-d92bb03c52fd

import Mathlib
import Definitions.hex_52.hex_03.Def_perishable_inventory_marks
import Theorems.hex_ab.hex_68.Thm_PerishableInventory_one_level_guarantee_root
import Theorems.hex_f5.hex_24.Thm_PerishableInventory_marks_procedure_excess
import Theorems.hex_57.hex_7d.Thm_PerishableInventory_marks_procedure_draws
import Theorems.hex_1c.hex_b0.Thm_PerishableInventory_newsvendor_lower_bound

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
open PerishableInventory

/-! Sketch for `computing_a_base_stock_marks` (Proposition 2). It reduces the proposition to the
OPEN items `one_level_guarantee_root` (Theorem 1), `marks_procedure_excess` and
`marks_procedure_draws`, plus the PROVED item `newsvendor_lower_bound`. -/

/-- The lower quantile `ℓ = F⁻¹(p / (p + h + w))` meets its level: `p / (p + h + w) ≤ F(ℓ)`. -/
theorem p2_calibLow_cdf_ge (μ : Measure ℝ) [IsProbabilityMeasure μ] (h p w : ℝ) (hh : 0 < h)
    (hp : 0 < p) (hw : 0 ≤ w) :
    p / (p + h + w) ≤ (μ (Set.Iic (calibLow μ h p w))).toReal := by
  have hρ1 : p / (p + h + w) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hcdf : ∀ y, (μ (Set.Iic y)).toReal = cdf μ y := fun y => by
    rw [cdf_eq_real, measureReal_def]
  have hne : {y : ℝ | p / (p + h + w) ≤ (μ (Set.Iic y)).toReal}.Nonempty := by
    obtain ⟨y, hy1⟩ := ((tendsto_cdf_atTop μ).eventually (lt_mem_nhds hρ1)).exists
    exact ⟨y, show p / (p + h + w) ≤ (μ (Set.Iic y)).toReal by rw [hcdf]; exact hy1.le⟩
  unfold calibLow lowerQuantile
  set z := sInf {y : ℝ | p / (p + h + w) ≤ (μ (Set.Iic y)).toReal}
  have hrc : Tendsto (cdf μ) (𝓝[>] z) (𝓝 (cdf μ z)) :=
    ((cdf μ).right_continuous z).tendsto.mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
  have hev : ∀ᶠ y in 𝓝[>] z, p / (p + h + w) ≤ cdf μ y := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    obtain ⟨a, ha, hay⟩ := exists_lt_of_csInf_lt hne hy
    rw [← hcdf]
    exact (show p / (p + h + w) ≤ (μ (Set.Iic a)).toReal from ha).trans
      (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.Iic_subset_Iic.2 hay.le)))
  rw [hcdf]
  exact ge_of_tendsto hrc hev

/-- `g(y) ≥ 0`. -/
theorem p2_mismatch_nonneg (μ : Measure ℝ) (h p y : ℝ) (hh : 0 ≤ h) (hp : 0 ≤ p) :
    0 ≤ mismatch μ h p y := by
  unfold mismatch
  exact integral_nonneg (fun x => add_nonneg (mul_nonneg hh (le_max_left _ _))
    (mul_nonneg hp (le_max_left _ _)))

/-- `h (z - c) F(c) ≤ h E(z - D)⁺ ≤ g(z)`. -/
theorem p2_mismatch_ge (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ)
    (h p : ℝ) (hh : 0 < h) (hp : 0 < p) (z c : ℝ) :
    h * ((z - c) * (μ (Set.Iic c)).toReal) ≤ mismatch μ h p z := by
  have hposI : Integrable (fun y : ℝ => max 0 (z - y)) μ := by
    have := ((integrable_const z).sub hint).pos_part
    refine this.congr (Eventually.of_forall fun y => ?_)
    simp [max_comm]
  have hneg : Integrable (fun y : ℝ => max 0 (y - z)) μ := by
    have := (hint.sub (integrable_const z)).pos_part
    refine this.congr (Eventually.of_forall fun y => ?_)
    simp [max_comm]
  have hind : ∫ y, (Set.Iic c).indicator (fun _ => z - c) y ∂μ
      = (μ (Set.Iic c)).toReal * (z - c) := by
    rw [integral_indicator_const _ measurableSet_Iic, measureReal_def, smul_eq_mul]
  have hmono : ∫ y, (Set.Iic c).indicator (fun _ => z - c) y ∂μ ≤ ∫ y, max 0 (z - y) ∂μ := by
    apply integral_mono ((integrable_const _).indicator measurableSet_Iic) hposI
    intro y
    by_cases hy : y ∈ Set.Iic c
    · rw [Set.indicator_of_mem hy]
      have hy' : y ≤ c := hy
      exact le_max_of_le_right (by linarith)
    · rw [Set.indicator_of_notMem hy]
      exact le_max_left _ _
  have hAB : h * ∫ y, max 0 (z - y) ∂μ ≤ mismatch μ h p z := by
    unfold mismatch
    rw [← integral_const_mul]
    apply integral_mono_of_nonneg
    · exact Eventually.of_forall (fun y => mul_nonneg hh.le (le_max_left _ _))
    · exact (hposI.const_mul h).add (hneg.const_mul p)
    · exact Eventually.of_forall
        (fun y => le_add_of_nonneg_right (mul_nonneg hp.le (le_max_left _ _)))
  calc h * ((z - c) * (μ (Set.Iic c)).toReal)
      = h * ∫ y, (Set.Iic c).indicator (fun _ => z - c) y ∂μ := by rw [hind]; ring
    _ ≤ h * ∫ y, max 0 (z - y) ∂μ := mul_le_mul_of_nonneg_left hmono hh.le
    _ ≤ mismatch μ h p z := hAB

/-- Real-number core of the cost claim: the excess term of the procedure is at most
`(γ - 1) B` once `B ≥ h d p / (p + h + w)` for `d > 0`. -/
theorem p2_real_excess (h p w x d B : ℝ) (hh : 0 < h) (hp : 0 < p) (hw : 0 ≤ w)
    (hx0 : 0 < x) (hx1 : x < 1) (hB0 : 0 ≤ B)
    (hB : 0 < d → h * d * (p / (p + h + w)) ≤ B) :
    max 0 d * markBound h p w / Real.sqrt (markIterations h p w x)
      ≤ (1 / (1 - x) - 1) * B := by
  have h1x : 0 < 1 - x := by linarith
  have hγ : 0 < 1 / (1 - x) - 1 := by
    have e : 1 / (1 - x) - 1 = x / (1 - x) := by field_simp; ring
    rw [e]; exact div_pos hx0 h1x
  rcases le_or_gt d 0 with hd | hd
  · rw [max_eq_left hd, zero_mul, zero_div]
    exact mul_nonneg hγ.le hB0
  · rw [max_eq_right hd.le]
    have hH0 : 0 < markBound h p w := lt_of_lt_of_le hp (le_max_left _ _)
    have hS : 0 < p + h + w := by linarith
    obtain ⟨K, hK⟩ : ∃ K : ℝ,
        K = markBound h p w * (p + h + w) / (h * p * (1 / (1 - x) - 1)) := ⟨_, rfl⟩
    have hK0 : 0 < K := by
      rw [hK]; exact div_pos (mul_pos hH0 hS) (mul_pos (mul_pos hh hp) hγ)
    have hn : K ^ 2 ≤ (markIterations h p w x : ℝ) := by
      rw [hK]; unfold markIterations; exact Nat.le_ceil _
    have hsq : K ≤ Real.sqrt (markIterations h p w x) := by
      calc K = Real.sqrt (K ^ 2) := (Real.sqrt_sq hK0.le).symm
        _ ≤ _ := Real.sqrt_le_sqrt hn
    have h1 : markBound h p w / Real.sqrt (markIterations h p w x) ≤ markBound h p w / K :=
      div_le_div_of_nonneg_left hH0.le hK0 hsq
    have h2 : markBound h p w / K = h * p * (1 / (1 - x) - 1) / (p + h + w) := by
      rw [hK]; field_simp
    calc d * markBound h p w / Real.sqrt (markIterations h p w x)
        = d * (markBound h p w / Real.sqrt (markIterations h p w x)) := by ring
      _ ≤ d * (markBound h p w / K) := mul_le_mul_of_nonneg_left h1 hd.le
      _ = (1 / (1 - x) - 1) * (h * d * (p / (p + h + w))) := by rw [h2]; ring
      _ ≤ (1 / (1 - x) - 1) * B := mul_le_mul_of_nonneg_left (hB hd) hγ.le

/-- `ℝ≥0∞` core of the cost claim. -/
theorem p2_ennreal_combine (I C1 Cs : ℝ≥0∞) (B γ e : ℝ) (hB : 0 ≤ B) (hγ : 1 ≤ γ)
    (hI : I ≤ C1 + ENNReal.ofReal e) (he : e ≤ (γ - 1) * B)
    (hroot : C1 - ENNReal.ofReal B ≤ ENNReal.ofReal γ * (Cs - ENNReal.ofReal B))
    (hlb : ENNReal.ofReal B ≤ Cs) : I ≤ ENNReal.ofReal γ * Cs := by
  calc I ≤ C1 + ENNReal.ofReal e := hI
    _ ≤ (C1 - ENNReal.ofReal B) + ENNReal.ofReal B + ENNReal.ofReal ((γ - 1) * B) :=
        add_le_add le_tsub_add (ENNReal.ofReal_le_ofReal he)
    _ ≤ ENNReal.ofReal γ * (Cs - ENNReal.ofReal B) + ENNReal.ofReal B
          + ENNReal.ofReal ((γ - 1) * B) := add_le_add (add_le_add hroot le_rfl) le_rfl
    _ = ENNReal.ofReal γ * (Cs - ENNReal.ofReal B) + ENNReal.ofReal γ * ENNReal.ofReal B := by
        have e1 : B + (γ - 1) * B = γ * B := by ring
        rw [add_assoc, ← ENNReal.ofReal_add hB (mul_nonneg (sub_nonneg.2 hγ) hB), e1,
          ENNReal.ofReal_mul (by linarith : (0 : ℝ) ≤ γ)]
    _ = ENNReal.ofReal γ * Cs := by rw [← mul_add, tsub_add_cancel_of_le hlb]

/-- `α = P(D ≥ z*) ≥ h / (p + h)`. -/
theorem p2_tail_ge (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (h p : ℝ) (hh : 0 < h) (hp : 0 < p) :
    ENNReal.ofReal (h / (p + h)) ≤ μ (Set.Ici (nvTarget μ h p)) := by
  -- every `y < z*` has `F(y) ≤ p / (p + h)`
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
  -- `μ(Iio z*) ≤ p / (p + h)` by continuity from below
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
  have hcompl : μ (Set.Ici (nvTarget μ h p)) = 1 - μ (Set.Iio (nvTarget μ h p)) := by
    rw [← prob_compl_eq_one_sub measurableSet_Iio, Set.compl_Iio]
  rw [hcompl]
  calc ENNReal.ofReal (h / (p + h)) = 1 - ENNReal.ofReal (p / (p + h)) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (div_nonneg hp.le (by linarith))]
        congr 1
        field_simp
        ring
    _ ≤ 1 - μ (Set.Iio (nvTarget μ h p)) := tsub_le_tsub_left hIio _

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ)
    (hh : 0 < h) (hp : 0 < p) (hw : 0 ≤ w) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (hψ : Real.exp 1 * (1 - x) * x ^ (x / (1 - x)) = 1) (S : DemandEnv μ) :
    ∫⁻ ω, avgCost S m h p w (fun _ _ => markStock μ m h p w x (fun i => S.D i ω)) ∂S.P
        ≤ ENNReal.ofReal (1 / (1 - x)) * optCost μ m h p w ∧
      ∫⁻ ω, (markDraws μ m h p w x (fun i => S.D i ω) : ℝ≥0∞) ∂S.P
        ≤ ENNReal.ofReal ((markIterations h p w x : ℝ) * (p + h) / h) := by
  constructor
  · -- cost claim
    have hB0 : 0 ≤ nvCost μ h p := p2_mismatch_nonneg μ h p _ hh.le hp.le
    have hγ1 : 1 ≤ 1 / (1 - x) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    have hBd : 0 < nvTarget μ h p - calibLow μ h p w →
        h * (nvTarget μ h p - calibLow μ h p w) * (p / (p + h + w)) ≤ nvCost μ h p := by
      intro hd
      have h1 := p2_mismatch_ge μ hint h p hh hp (nvTarget μ h p) (calibLow μ h p w)
      have h2 := p2_calibLow_cdf_ge μ h p w hh hp hw
      have h3 : h * (nvTarget μ h p - calibLow μ h p w) * (p / (p + h + w))
          ≤ h * ((nvTarget μ h p - calibLow μ h p w) *
              (μ (Set.Iic (calibLow μ h p w))).toReal) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hd.le) hh.le
      exact h3.trans h1
    have hreal := p2_real_excess h p w x (nvTarget μ h p - calibLow μ h p w) (nvCost μ h p)
      hh hp hw hx0 hx1 hB0 hBd
    exact p2_ennreal_combine _ _ _ (nvCost μ h p) (1 / (1 - x)) _ hB0 hγ1
      (marks_procedure_excess μ hμ hint m hm h p w hh hp hw x hx0 hx1 S) hreal
      (one_level_guarantee_root μ hμ hint m hm h p w hh hp hw x hx0 hx1 hψ).2
      (newsvendor_lower_bound μ hμ hint m hm h p w hh hp hw)
  · -- draws claim
    have hα := p2_tail_ge μ hμ h p hh hp
    have hq : 0 < h / (p + h) := div_pos hh (by linarith)
    calc ∫⁻ ω, (markDraws μ m h p w x (fun i => S.D i ω) : ℝ≥0∞) ∂S.P
        ≤ (markIterations h p w x : ℝ≥0∞) / μ (Set.Ici (nvTarget μ h p)) :=
          marks_procedure_draws μ hμ hint m hm h p w hh hp hw x hx0 hx1 S
      _ ≤ (markIterations h p w x : ℝ≥0∞) / ENNReal.ofReal (h / (p + h)) :=
          ENNReal.div_le_div_left hα _
      _ = ENNReal.ofReal ((markIterations h p w x : ℝ) * (p + h) / h) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos hq]
          congr 1
          field_simp
