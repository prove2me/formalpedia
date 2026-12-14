-- Prove2me | solution 1 for PerishableInventory.newsvendor_target_optimal_continuous
-- status  : ACCEPTED   (prove)
-- author  : @Ming Hu
-- created : 2026-12-14T04:07:54.502472+00:00
-- url     : https://prove2.me/submissions/15948fd2-46f6-4300-8bb6-c1fdca5d035a

import Mathlib
import Definitions.hex_66.hex_49.Def_perishable_inventory_onhand
import Theorems.hex_43.hex_fe.Thm_PerishableInventory_newsvendor_target_optimal_iff

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
open PerishableInventory

/-! `newsvendor_target_optimal_continuous`: with no atom at `z* > 0`, `P(D < z*) = p / (p + h)`,
so the net saving of the last unit is zero and, for `w > 0`, Theorem 3 (`newsvendor_target_optimal_iff`)
says the fixed target `z*` is optimal iff `b(z*) = 0`. -/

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

/-- The expiry frequency is at most one. -/
lemma ra_freq_le_one {μ : Measure ℝ} (S : DemandEnv μ) (m : ℕ) (s : ℝ) :
    expiryFrequency S m s ≤ 1 := by
  unfold expiryFrequency
  refine limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall (fun n => ?_))
  have hsum : ∑ t ∈ Finset.range n, S.P {ω | 0 < expiry m (fun k => S.D k ω) (fun _ => s) t}
      ≤ (n : ℝ≥0∞) := by
    calc ∑ t ∈ Finset.range n, S.P {ω | 0 < expiry m (fun k => S.D k ω) (fun _ => s) t}
        ≤ ∑ t ∈ Finset.range n, (1 : ℝ≥0∞) := Finset.sum_le_sum (fun t _ => prob_le_one)
      _ = (n : ℝ≥0∞) := by simp
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  · calc (n : ℝ≥0∞)⁻¹ * ∑ t ∈ Finset.range n,
          S.P {ω | 0 < expiry m (fun k => S.D k ω) (fun _ => s) t}
        ≤ (n : ℝ≥0∞)⁻¹ * n := mul_le_mul_right hsum _
      _ = 1 := ENNReal.inv_mul_cancel (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top n)
      _ ≤ 1 := le_rfl

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ)
    (hh : 0 < h) (hp : 0 < p) (hw : 0 < w) (hz : 0 < nvTarget μ h p)
    (hcont : μ {nvTarget μ h p} = 0) (S : DemandEnv μ) :
    (μ (Set.Iio (nvTarget μ h p))).toReal = p / (p + h) ∧
      (avgCost S m h p w (fun _ _ => nvTarget μ h p) = optCost μ m h p w ↔
        expiryFrequency S m (nvTarget μ h p) = 0) := by
  set z := nvTarget μ h p with hzdef
  have hIic : μ (Set.Iic z) = μ (Set.Iio z) := by
    refine le_antisymm ?_ (measure_mono Set.Iio_subset_Iic_self)
    calc μ (Set.Iic z) = μ (Set.Iio z ∪ {z}) := by rw [Set.Iio_union_right]
      _ ≤ μ (Set.Iio z) + μ {z} := measure_union_le _ _
      _ = μ (Set.Iio z) := by rw [hcont, add_zero]
  have hF : (μ (Set.Iio z)).toReal = p / (p + h) := by
    refine le_antisymm (ra_Iio_le μ hμ h p hh hp) ?_
    rw [← hIic]
    exact ra_cdf_ge μ h p hh hp
  refine ⟨hF, ?_⟩
  obtain ⟨h1, -⟩ := newsvendor_target_optimal_iff μ hμ hint m hm h p w hh hp hw.le hz S
  rw [h1, hF]
  have e : p - (p + h) * (p / (p + h)) = 0 := by
    field_simp
    ring
  rw [e]
  have hb : expiryFrequency S m z ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    (ra_freq_le_one S m z)
  constructor
  · intro H
    have h0 : (expiryFrequency S m z).toReal ≤ 0 := by
      by_contra hc
      push Not at hc
      have := mul_pos hw hc
      linarith
    have h00 : (expiryFrequency S m z).toReal = 0 := le_antisymm h0 ENNReal.toReal_nonneg
    rcases (ENNReal.toReal_eq_zero_iff _).1 h00 with h2 | h2
    · exact h2
    · exact absurd h2 hb
  · intro H
    rw [H, ENNReal.toReal_zero, mul_zero]
