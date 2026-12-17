-- Prove2me | solution 1 for SwitchbackFLD.geometric_horizon_limit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:03:11.732917+00:00
-- url     : https://prove2.me/submissions/f5186589-1862-4256-848c-495f619c4ed5

import Mathlib
open Filter Topology
private theorem geom_mass (d : ℝ) (hd : 0 < d) (hd' : d < 1) :
    HasSum (fun k : ℕ => d * (1-d)^k) 1 := by
  have h := (hasSum_geometric_of_lt_one (sub_nonneg.mpr hd'.le) (sub_lt_self 1 hd)).mul_left d
  simpa [sub_sub_cancel, hd.ne'] using h

theorem solution (a : ℕ → ℝ) (L : ℝ) (ha : Tendsto a atTop (𝓝 L)) :
    Tendsto (fun d : ℝ => ∑' k : ℕ, d * (1-d)^k * a k) (𝓝[>] 0) (𝓝 L) := by
  obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto a ha).exists_norm_le
  have bd (k : ℕ) : |a k| ≤ B := hB _ ⟨k,rfl⟩
  rw [Metric.tendsto_nhds]
  intro e he
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp ha) (e/2) (half_pos he))
  let C := (N:ℝ)*(B+|L|)
  have hsmall : ∀ᶠ d : ℝ in 𝓝[>] 0, d*C < e/2 := by
    apply (tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.mul continuous_const).continuousAt.tendsto).eventually_lt_const
    simpa using half_pos he
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0:ℝ)<1)), hsmall] with d hd hd' hdc
  change 0 < d at hd
  change d < 1 at hd'
  let W := fun k : ℕ => d*(1-d)^k
  have W0 (k) : 0 ≤ W k := mul_nonneg hd.le (pow_nonneg (sub_nonneg.mpr hd'.le) _)
  have Wd (k) : W k ≤ d := by
    exact mul_le_of_le_one_right hd.le (pow_le_one₀ (sub_nonneg.mpr hd'.le) (by linarith))
  have hmass : HasSum W 1 := geom_mass d hd hd'
  have habs (k) : |a k-L| ≤ B+|L| := (abs_sub ..).trans (add_le_add (bd k) le_rfl)
  have hseries {f : ℕ → ℝ} {M : ℝ} (h : ∀ k, |f k| ≤ M) : Summable (fun k => W k * f k) :=
    Summable.of_norm_bounded (hmass.summable.mul_right M) (fun k => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (W0 k)]
      exact mul_le_mul_of_nonneg_left (h k) (W0 k))
  let g := fun k : ℕ => if k < N then d*(B+|L|) else 0
  have gs : HasSum g (d*C) := by
    have hfinite : HasSum g (∑ k ∈ Finset.range N, g k) :=
      hasSum_sum_of_ne_finset_zero (fun i hi => if_neg (by simpa using hi))
    convert hfinite using 1
    rw [Finset.sum_congr rfl (g := fun _ => d*(B+|L|)) (fun i hi => if_pos (Finset.mem_range.mp hi))]
    simp [C]; ring
  have es := (hmass.mul_right (e/2)).add gs
  have point (k) : |W k * (a k-L)| ≤ W k*(e/2) + g k := by
    rw [abs_mul,abs_of_nonneg (W0 k)]
    by_cases hk : k<N
    · simp only [g, if_pos hk]
      exact le_add_of_nonneg_of_le (mul_nonneg (W0 k) (half_pos he).le) (mul_le_mul (Wd k) (habs k) (abs_nonneg _) hd.le)
    · have ht := (hN k (by omega)).le
      simpa [g,hk,Real.dist_eq] using mul_le_mul_of_nonneg_left ht (W0 k)
  rw [Real.dist_eq]
  change |(∑' k, W k*a k) - L| < e
  have diff : (∑' k, W k*(a k-L)) = (∑' k, W k*a k) - L := by
    simp_rw [mul_sub]
    rw [(hseries bd).tsum_sub (hmass.summable.mul_right L), (hmass.mul_right L).tsum_eq,one_mul]
  rw [← diff]
  calc
    _ ≤ ∑' k, |W k*(a k-L)| := by simpa only [← Real.norm_eq_abs] using norm_tsum_le_tsum_norm (hseries habs).norm
    _ ≤ _ := (hseries habs).abs.tsum_le_tsum point es.summable
    _ < e := by rw [es.tsum_eq]; linarith
