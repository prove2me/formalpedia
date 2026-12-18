-- Prove2me | solution 1 for QuantumSepPoly.Frobenius.disk_net_spec
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:13:24.588091+00:00
-- url     : https://prove2.me/submissions/536cf442-6b2c-428c-9701-0435f1e17982

import Definitions.hex_0c.hex_7b.Def_QuantumSepPoly_Frobenius_DiskNet

open QuantumSepPoly.Frobenius

namespace L56

lemma norm_diskClip_le {κ : ℝ} (hκ : 0 ≤ κ) (z : ℂ) : ‖diskClip κ z‖ ≤ κ := by
  unfold diskClip
  split_ifs with h
  · exact h
  · replace h := not_le.mp h
    have hz : 0 < ‖z‖ := lt_of_le_of_lt hκ h
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hκ hz.le), div_mul_cancel₀ _ hz.ne']

lemma dist_diskClip_le {κ : ℝ} (hκ : 0 ≤ κ) (z w : ℂ) (hz : ‖z‖ ≤ κ) :
    ‖z - diskClip κ w‖ ≤ 2 * ‖z - w‖ := by
  unfold diskClip
  split_ifs with h
  · nlinarith [norm_nonneg (z - w)]
  · replace h := not_le.mp h
    have hw : 0 < ‖w‖ := lt_of_le_of_lt hκ h
    have h1 : ‖w - (κ / ‖w‖ : ℝ) • w‖ = ‖w‖ - κ := by
      rw [show w - (κ / ‖w‖ : ℝ) • w = ((1 - κ / ‖w‖ : ℝ)) • w by rw [sub_smul, one_smul],
        norm_smul, Real.norm_eq_abs, abs_of_nonneg]
      · field_simp
      · rw [sub_nonneg, div_le_one hw]; exact h.le
    have h2 : ‖w‖ - κ ≤ ‖z - w‖ := by
      have := norm_sub_norm_le w z
      rw [norm_sub_rev] at this; linarith
    calc ‖z - (κ / ‖w‖ : ℝ) • w‖ = ‖(z - w) + (w - (κ / ‖w‖ : ℝ) • w)‖ := by congr 1; abel
      _ ≤ ‖z - w‖ + ‖w - (κ / ‖w‖ : ℝ) • w‖ := norm_add_le _ _
      _ ≤ 2 * ‖z - w‖ := by rw [h1]; linarith

lemma round_bounds {x h κ : ℝ} {N : ℕ} (hh : 0 < h) (hx : |x| ≤ κ) (hN : 2 * κ / h + 1 ≤ N) :
    0 ≤ round (x / h) + N ∧ round (x / h) + N < 2 * N + 1 := by
  have hr := abs_sub_round (x / h)
  have hxh : |x / h| ≤ κ / h := by rw [abs_div, abs_of_pos hh]; exact div_le_div_of_nonneg_right hx hh.le
  have hκh : 0 ≤ κ / h := le_trans (abs_nonneg _) hxh
  rw [abs_le] at hxh
  rw [abs_le] at hr
  have h2 : (2 * κ / h) = 2 * (κ / h) := by ring
  constructor
  · have : (-(N : ℝ)) ≤ (round (x / h) : ℝ) := by linarith
    exact_mod_cast (by linarith : (0 : ℝ) ≤ (round (x / h) : ℝ) + N)
  · have : ((round (x / h) : ℝ) + N) < 2 * N + 1 := by linarith
    exact_mod_cast this

lemma diskNet_isNet {κ ε : ℝ} (hκ : 0 ≤ κ) (hε : 0 < ε) : IsDiskNet (diskNet κ ε) κ ε := by
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · unfold diskNet at hz
    rw [List.mem_toFinset] at hz
    unfold diskGrid at hz
    simp only [List.mem_flatMap, List.mem_map] at hz
    obtain ⟨a, -, b, -, rfl⟩ := hz
    exact norm_diskClip_le hκ _
  · set N := Nat.ceil (4 * κ / ε) + 1 with hNdef
    set h := ε / 2 with hh
    have hh0 : 0 < h := by positivity
    have hN : 2 * κ / h + 1 ≤ N := by
      have := Nat.le_ceil (4 * κ / ε)
      rw [hNdef]; push_cast
      have e : 2 * κ / h = 4 * κ / ε := by rw [hh]; field_simp; ring
      rw [e]; linarith
    have hre : |z.re| ≤ κ := le_trans (Complex.abs_re_le_norm z) hz
    have him : |z.im| ≤ κ := le_trans (Complex.abs_im_le_norm z) hz
    obtain ⟨ha0, ha1⟩ := round_bounds hh0 hre hN
    obtain ⟨hb0, hb1⟩ := round_bounds hh0 him hN
    set a := (round (z.re / h) + N).toNat
    set b := (round (z.im / h) + N).toNat
    have hac : ((a : ℝ) - N) = (round (z.re / h) : ℝ) := by
      have : ((a : ℤ) : ℝ) = ((round (z.re / h) + N : ℤ) : ℝ) := by
        rw [Int.toNat_of_nonneg ha0]
      push_cast at this; linarith
    have hbc : ((b : ℝ) - N) = (round (z.im / h) : ℝ) := by
      have : ((b : ℤ) : ℝ) = ((round (z.im / h) + N : ℤ) : ℝ) := by
        rw [Int.toNat_of_nonneg hb0]
      push_cast at this; linarith
    set w : ℂ := ((((a : ℝ) - N) * ε / 2 : ℝ) : ℂ) + Complex.I * (((b : ℝ) - N) * ε / 2)
    refine ⟨diskClip κ w, ?_, ?_⟩
    · unfold diskNet; rw [List.mem_toFinset]; unfold diskGrid
      simp only [List.mem_flatMap, List.mem_map, List.mem_range]
      refine ⟨a, ?_, b, ?_, rfl⟩
      · have : (a : ℤ) < 2 * N + 1 := by rw [Int.toNat_of_nonneg ha0]; exact ha1
        have ha' : a < 2 * N + 1 := by exact_mod_cast this
        simp
        exact Nat.lt_succ_iff.mp ha'
      · have : (b : ℤ) < 2 * N + 1 := by rw [Int.toNat_of_nonneg hb0]; exact hb1
        have hb' : b < 2 * N + 1 := by exact_mod_cast this
        simp
        exact Nat.lt_succ_iff.mp hb'
    · have hzw : ‖z - w‖ ≤ ε / 2 := by
        have hwre : w.re = ((a : ℝ) - N) * ε / 2 := by simp [w]
        have hwim : w.im = ((b : ℝ) - N) * ε / 2 := by simp [w]
        have e1 : |(z - w).re| ≤ h / 2 := by
          rw [Complex.sub_re, hwre, hac]
          have hr := abs_sub_round (z.re / h)
          have : z.re - (round (z.re / h) : ℝ) * ε / 2 = h * (z.re / h - round (z.re / h)) := by
            rw [hh]; field_simp
          rw [this, abs_mul, abs_of_pos hh0]
          nlinarith
        have e2 : |(z - w).im| ≤ h / 2 := by
          rw [Complex.sub_im, hwim, hbc]
          have hr := abs_sub_round (z.im / h)
          have : z.im - (round (z.im / h) : ℝ) * ε / 2 = h * (z.im / h - round (z.im / h)) := by
            rw [hh]; field_simp
          rw [this, abs_mul, abs_of_pos hh0]
          nlinarith
        calc ‖z - w‖ ≤ |(z - w).re| + |(z - w).im| := Complex.norm_le_abs_re_add_abs_im _
          _ ≤ h / 2 + h / 2 := add_le_add e1 e2
          _ ≤ ε / 2 := by rw [hh]; linarith
      calc ‖z - diskClip κ w‖ ≤ 2 * ‖z - w‖ := dist_diskClip_le hκ z w hz
        _ ≤ ε := by linarith

end L56

namespace L56

lemma card_le (κ ε : ℝ) : ((diskNet κ ε).card : ℝ) ≤ ((2 * (Nat.ceil (4 * κ / ε) + 1) + 1) ^ 2 : ℕ) := by
  have h1 : (diskNet κ ε).card ≤ (diskGrid κ ε).length := List.toFinset_card_le _
  have h2 : (diskGrid κ ε).length = (2 * (Nat.ceil (4 * κ / ε) + 1) + 1) ^ 2 := by
    unfold diskGrid
    simp [List.length_flatMap, sq]
  rw [h2] at h1
  exact_mod_cast h1

end L56

theorem solution : ∃ cnet : ℝ, 0 < cnet ∧ ∀ κ ε : ℝ, 0 ≤ κ → 0 < ε →
  (diskNet κ ε).Nonempty ∧ IsDiskNet (diskNet κ ε) κ ε ∧
  ((diskNet κ ε).card : ℝ) ≤ cnet * max 1 (κ^2/ε^2) := by
  refine ⟨169, by norm_num, fun κ ε hκ hε => ?_⟩
  have hnet := L56.diskNet_isNet hκ hε
  refine ⟨?_, hnet, ?_⟩
  · obtain ⟨w, hw, -⟩ := hnet.2 0 (by rw [norm_zero]; exact hκ)
    exact ⟨w, hw⟩
  · refine le_trans (L56.card_le κ ε) ?_
    set t := κ / ε with ht
    have ht0 : 0 ≤ t := div_nonneg hκ hε.le
    have e4 : 4 * κ / ε = 4 * t := by rw [ht]; ring
    have hc : (Nat.ceil (4 * κ / ε) : ℝ) < 4 * t + 1 := by
      have := Nat.ceil_lt_add_one (show (0:ℝ) ≤ 4 * κ / ε by positivity)
      rw [e4] at this ⊢
      exact this
    have hsq : κ ^ 2 / ε ^ 2 = t ^ 2 := by rw [ht, div_pow]
    rw [hsq]
    push_cast
    have hN : (2 * ((Nat.ceil (4 * κ / ε) : ℝ) + 1) + 1) ≤ 8 * t + 5 := by linarith
    have hpos : 0 ≤ (2 * ((Nat.ceil (4 * κ / ε) : ℝ) + 1) + 1) := by positivity
    rcases le_or_gt t 1 with h | h
    · have hm : max 1 (t ^ 2) = 1 := max_eq_left (by nlinarith)
      rw [hm]
      nlinarith
    · have hm : max 1 (t ^ 2) = t ^ 2 := max_eq_right (by nlinarith)
      rw [hm]
      nlinarith
