-- Prove2me | solution 1 for StationaryBipMatching.alg3_sharpened_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:43:16.991925+00:00
-- url     : https://prove2.me/submissions/6daef696-8ffd-4c7b-b1a6-0fb0b8c2a7ce

import Theorems.hex_f1.hex_83.Thm_StationaryBipMatching_offline_independent_tail_improvement
import Theorems.hex_36.hex_f0.Thm_StationaryBipMatching_stationary_reward_from_tails
import Theorems.hex_f4.hex_e9.Thm_StationaryBipMatching_offline_gain_dominates_independent

open StationaryBipMatching MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

theorem solution : ∃ δ : ℝ, 0 < δ ∧ ∀ (m k : ℕ) (M : Market m k) (x : LPSol m k),
    M.IsTLPoffOptimal x → M.gain (M.alg3Policy x) ≥
      (((1 - 1 / Real.sqrt (Real.exp 1) + δ) * M.lpGain x : ℝ) : EReal) := by
  obtain ⟨δ,hδ,himp⟩ := offline_independent_tail_improvement
  refine ⟨δ,hδ,?_⟩
  intro m k M x hx
  let u := fun i => 1-Real.exp (-(M.offRate i / M.patience i))
  let d := fun i => M.patience i + ∑ j, M.onRate j * M.pOff x i j
  let R := fun i => (M.offRate i / d i).toNNReal
  have hu (i) : 0 < u i := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos (M.offRate_pos i) (M.patience_pos i))))
  have hp (i j) : 0≤M.pOff x i j ∧ M.pOff x i j≤1 := by
    have he := hx.1.2.1 j {i}
    simp only [Finset.sum_singleton] at he
    exact ⟨div_nonneg (div_nonneg (hx.1.2.2.1 i j) (M.onRate_pos j).le) (hu i).le,
      (div_le_one (hu i)).mpr ((div_le_iff₀ (M.onRate_pos j)).mpr (by simpa [u,mul_comm] using he))⟩
  have hd (i) : 0<d i := add_pos_of_pos_of_nonneg (M.patience_pos i)
    (Finset.sum_nonneg fun j _ => mul_nonneg (M.onRate_pos j).le (hp i j).1)
  have hR (i) : let t := M.offRate i / M.patience i
                let v := 1 - Real.exp (-t)
                t*v/(v+t) ≤ (R i : ℝ) := by
    let t := M.offRate i/M.patience i
    have ht : 0<t := div_pos (M.offRate_pos i) (M.patience_pos i)
    change t * u i / (u i+t) ≤ (R i:ℝ)
    rw [show (R i:ℝ) = M.offRate i / d i from Real.coe_toNNReal _ (div_pos (M.offRate_pos i) (hd i)).le]
    have he (j) : M.onRate j * M.pOff x i j = x.edge i j / u i := by
      change M.onRate j * ((x.edge i j / M.onRate j) / u i) = _
      field_simp [(M.onRate_pos j).ne',(hu i).ne']
    have hflow := hx.1.1 i
    have hle : d i ≤ M.patience i + M.offRate i/u i := by
      dsimp [d]; simp_rw [he,← Finset.sum_div]
      exact add_le_add_right (div_le_div_of_nonneg_right (by linarith [hx.1.2.2.2 i]) (hu i).le) _
    calc
      _ = M.offRate i / (M.patience i + M.offRate i/u i) := by
        dsimp [t]; field_simp [(hu i).ne',(M.patience_pos i).ne']
      _ ≤ _ := div_le_div_of_nonneg_left (M.offRate_pos i).le (hd i) hle
  let a := 1 - 1 / Real.sqrt (Real.exp 1) + δ
  have ha : 0 ≤ a := by
    have h := Real.one_le_exp (show (0:ℝ)≤1/2 by norm_num)
    rw [Real.exp_half] at h
    have h' := (div_le_one (lt_of_lt_of_le zero_lt_one h)).mpr h
    dsimp [a]; linarith
  have per (j) := stationary_reward_from_tails M x (M.pOff x) R j a ha
    (fun i => hx.1.2.2.1 i j) hp (fun w _ => himp M x hx.1 j _ R hR)
  have hnn (j) : 0 ≤ M.lpGainSet x {j} := by
    simp only [Market.lpGainSet,Finset.sum_singleton]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (M.reward_nonneg i j) (hx.1.2.2.1 i j)
  have hs : a * M.lpGain x = ∑ j, a * M.lpGainSet x {j} := by
    simp only [Market.lpGainSet,Market.lpGain,Finset.sum_singleton,← Finset.mul_sum]
    rw [Finset.sum_comm]
  apply le_trans _ (offline_gain_dominates_independent M x hx)
  trans (ENNReal.ofReal (a * M.lpGain x) : EReal)
  · rw [EReal.coe_ennreal_ofReal]; exact_mod_cast le_max_left _ _
  · apply EReal.coe_ennreal_strictMono.monotone
    rw [hs,ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg ha (hnn i))]
    exact Finset.sum_le_sum fun j _ => per j
