-- Prove2me | solution 1 for AuctionsOfAuctions.claim_1
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:14:26.835484+00:00
-- url     : https://prove2.me/submissions/087b6fe6-9144-4c05-8899-8894c67f7e5c

import Mathlib
import Definitions.hex_6c.hex_7d.Def_AuctionsOfAuctions_Model

open AuctionsOfAuctions Finset MeasureTheory

private lemma cdf_strict (D : ValuationDist) : StrictMonoOn D.F (Set.Icc 0 1) := by
  intro x hx y hy hxy
  have hint : ∀ z ∈ Set.Icc (0 : ℝ) 1, IntervalIntegrable D.f volume 0 z :=
    fun z hz => (D.continuousOn_f.mono
      (Set.Icc_subset_Icc le_rfl hz.2)).intervalIntegrable_of_Icc hz.1
  unfold ValuationDist.F
  rw [← sub_pos, intervalIntegral.integral_interval_sub_left (hint y hy) (hint x hx)]
  exact intervalIntegral.intervalIntegral_pos_of_pos_on
    ((hint x hx).symm.trans (hint y hy))
    (fun z hz => D.pos_f z ⟨hx.1.trans_lt hz.1, hz.2.trans_le hy.2⟩) hxy

private lemma cdf_interior (D : ValuationDist) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    D.F x ∈ Set.Ioo (0 : ℝ) 1 := by
  have hc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.le⟩
  have h0 : D.F 0 = 0 := by simp [ValuationDist.F]
  have h1 : D.F 1 = 1 := D.integral_f
  exact ⟨h0 ▸ cdf_strict D (Set.left_mem_Icc.mpr zero_le_one) hc hx.1,
    h1 ▸ cdf_strict D hc (Set.right_mem_Icc.mpr zero_le_one) hx.2⟩

private lemma lam_one_pos (D : ValuationDist) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    0 < D.lam 1 x := by
  simpa [ValuationDist.lam] using div_pos (D.pos_f x hx) (sub_pos.mpr (cdf_interior D hx).2)

-- Factor out the one-draw hazard using the mean of the reciprocal powers.
private lemma lam_factor (D : ValuationDist) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    {m : ℕ} (hm : 1 ≤ m) :
    D.lam m x = ((m : ℝ) / ∑ i ∈ range m, (D.F x)⁻¹ ^ i) * D.lam 1 x := by
  have h0 := (cdf_interior D hx).1.ne'
  have hgeom : (∑ i ∈ range m, (D.F x)⁻¹ ^ i) * (1 - D.F x) * D.F x ^ (m - 1) =
      1 - D.F x ^ m := by
    have he : 1 - D.F x = ((D.F x)⁻¹ - 1) * D.F x := by
      rw [sub_mul, inv_mul_cancel₀ h0, one_mul]
    rw [he, ← mul_assoc, geom_sum_mul, mul_assoc, ← pow_succ', Nat.sub_add_cancel hm,
      inv_pow, sub_mul, inv_mul_cancel₀ (pow_ne_zero m h0), one_mul]
  simp only [ValuationDist.lam, Nat.cast_one, Nat.sub_self, pow_zero, one_mul, pow_one]
  rw [← hgeom, mul_right_comm (m : ℝ), mul_div_mul_right _ _ (pow_ne_zero _ h0),
    div_mul_div_comm]

private lemma scale_succ_lt {r : ℝ} (hr : 1 < r) {m : ℕ} (hm : 1 ≤ m) :
    ((↑(m + 1 : ℕ) : ℝ) / ∑ i ∈ range (m + 1), r ^ i) <
      (m : ℝ) / ∑ i ∈ range m, r ^ i := by
  have hm0 := Nat.ne_of_gt hm
  have hr0 : 0 ≤ r := zero_le_one.trans hr.le
  have hs : (∑ i ∈ range m, r ^ i) < (m : ℝ) * r ^ m := by
    calc
      _ < ∑ _i ∈ range m, r ^ m :=
        sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hm0)
          (fun _ hi => pow_lt_pow_right₀ hr (mem_range.mp hi))
      _ = _ := by simp
  rw [div_lt_div_iff₀ (geom_sum_pos hr0 (Nat.succ_ne_zero m)) (geom_sum_pos hr0 hm0),
    sum_range_succ, Nat.cast_succ, add_mul, one_mul, mul_add]
  exact add_lt_add_of_le_of_lt le_rfl hs

theorem solution (D : ValuationDist) :
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, StrictAntiOn (fun m : ℕ => D.lam m x) {m : ℕ | 1 ≤ m}) ∧
    (StrictMonoOn (D.lam 1) (Set.Ioo 0 1) →
      ∀ m : ℕ, 1 ≤ m → StrictMonoOn (fun x => x * D.lam m x) (Set.Ico 0 1)) := by
  constructor
  · intro x hx
    refine strictAntiOn_of_succ_lt Set.ordConnected_Ici ?_
    intro m _ hm hm'
    change D.lam (m + 1) x < D.lam m x
    rw [lam_factor D hx (m := m + 1) hm', lam_factor D hx (m := m) hm]
    have hf := cdf_interior D hx
    exact mul_lt_mul_of_pos_right (scale_succ_lt ((one_lt_inv₀ hf.1).mpr hf.2) hm)
      (lam_one_pos D hx)
  · intro h m hm x hx y hy hxy
    change x * D.lam m x < y * D.lam m y
    have hy' : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1.trans_lt hxy, hy.2⟩
    have hfy := (cdf_interior D hy').1
    have hs := geom_sum_pos (inv_pos.mpr hfy).le (Nat.ne_of_gt hm)
    have hscale := div_pos (Nat.cast_pos.mpr hm : (0 : ℝ) < m) hs
    rw [lam_factor D hy' hm]
    rcases hx.1.eq_or_lt with hzero | hxpos
    · rw [← hzero, zero_mul]
      exact mul_pos hy'.1 (mul_pos hscale (lam_one_pos D hy'))
    have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hxpos, hx.2⟩
    have hfxy := cdf_strict D ⟨hx.1, hx.2.le⟩ ⟨hy.1, hy.2.le⟩ hxy
    have hinv := inv_anti₀ (cdf_interior D hx').1 hfxy.le
    rw [lam_factor D hx' hm]
    refine mul_lt_mul_of_pos hxy ?_ hxpos (mul_pos hscale (lam_one_pos D hy'))
    refine mul_lt_mul_of_nonneg_of_pos' ?_ (h hx' hy' hxy) (lam_one_pos D hx').le hscale
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg m) hs
      (sum_le_sum fun i _ => pow_le_pow_left₀ (inv_pos.mpr hfy).le hinv i)
