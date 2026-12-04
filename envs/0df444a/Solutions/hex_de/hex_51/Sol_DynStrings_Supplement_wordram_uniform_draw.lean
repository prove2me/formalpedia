-- Prove2me | solution 1 for DynStrings.Supplement.wordram_uniform_draw
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T20:34:51.570065+00:00
-- url     : https://prove2.me/submissions/661c0ceb-ef22-4f8f-af69-863fca9f5cfd

import Definitions.hex_33.hex_f3.Def_DynStrings_Supplement_WordRAM

open MeasureTheory Set DynStrings.Supplement

private theorem draw_measurable (r : ℕ) : Measurable (fun u : unitInterval => draw u r) := by
  unfold draw
  exact (measurable_subtype_coe.mul_const (r : ℝ)).nat_floor.min measurable_const

private theorem interval_mass {r j : ℕ} (hj : j < r) :
    volume {u : unitInterval | draw u r = j} = 1 / (r : ENNReal) := by
  have hr : (0 : ℝ) < r := by exact_mod_cast (Nat.zero_lt_of_lt hj)
  let lo : unitInterval := ⟨(j : ℝ) / r, div_nonneg (Nat.cast_nonneg _) hr.le,
    (div_le_one hr).2 (by exact_mod_cast hj.le)⟩
  let hi : unitInterval := ⟨((j : ℝ) + 1) / r, by positivity,
    (div_le_one hr).2 (by exact_mod_cast Nat.succ_le_of_lt hj)⟩
  have hlength : ((hi : ℝ) - (lo : ℝ)) = 1 / r := by
    dsimp [hi, lo]
    ring
  have hmass : ENNReal.ofReal (1 / (r : ℝ)) = 1 / (r : ENNReal) := by
    rw [ENNReal.ofReal_div_of_pos hr, ENNReal.ofReal_one, ENNReal.ofReal_natCast]
  by_cases hlast : j = r - 1
  · have hhi : (hi : ℝ) = 1 := by
      have hn : j + 1 = r := by omega
      have hN : (j : ℝ) + 1 = r := by exact_mod_cast hn
      change ((j : ℝ) + 1) / r = 1
      rw [hN, div_self hr.ne']
    have hset : {u : unitInterval | draw u r = j} = Icc lo hi := by
      ext u
      have hpos : 0 ≤ (u : ℝ) * (r : ℝ) := mul_nonneg u.2.1 hr.le
      change min ⌊(u : ℝ) * (r : ℝ)⌋₊ (r - 1) = j ↔
        ((lo : ℝ) ≤ (u : ℝ)) ∧ (u : ℝ) ≤ (hi : ℝ)
      rw [← hlast, min_eq_right_iff, Nat.le_floor_iff hpos, hhi]
      rw [and_iff_left u.2.2]
      exact (div_le_iff₀ hr).symm
    rw [hset, unitInterval.volume_Icc, hlength, hmass]
  · have hj' : j < r - 1 := by omega
    have hset : {u : unitInterval | draw u r = j} = Ico lo hi := by
      ext u
      have hpos : 0 ≤ (u : ℝ) * (r : ℝ) := mul_nonneg u.2.1 hr.le
      change min ⌊(u : ℝ) * (r : ℝ)⌋₊ (r - 1) = j ↔
        ((lo : ℝ) ≤ (u : ℝ)) ∧ (u : ℝ) < (hi : ℝ)
      rw [min_eq_iff]
      simp only [hj'.ne', false_and, or_false]
      rw [and_iff_left_of_imp (fun h => h ▸ hj'.le), Nat.floor_eq_iff hpos]
      exact and_congr (div_le_iff₀ hr).symm (lt_div_iff₀ hr).symm
    rw [hset, unitInterval.volume_Ico, hlength, hmass]

theorem solution :
    ∀ (k r j : ℕ), j < r →
      Measurable (fun ω : Coins => draw (ω k) r) ∧
      coinLaw {ω : Coins | draw (ω k) r = j} = 1 / (r : ENNReal) := by
  intro k r j hj
  have hmeas : Measurable (fun ω : Coins => ω k) := measurable_pi_apply _
  refine ⟨(draw_measurable r).comp hmeas, ?_⟩
  have hset : MeasurableSet {u : unitInterval | draw u r = j} :=
    (measurableSet_singleton j).preimage (draw_measurable r)
  have hmap := Measure.infinitePi_map_eval (fun _ : ℕ => (volume : Measure unitInterval)) k
  have h := congrArg (fun ν : Measure unitInterval => ν {u | draw u r = j}) hmap
  rw [Measure.map_apply hmeas hset] at h
  exact h.trans (interval_mass hj)
