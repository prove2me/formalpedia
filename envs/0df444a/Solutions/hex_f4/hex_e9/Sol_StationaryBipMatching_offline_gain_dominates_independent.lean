-- Prove2me | solution 1 for StationaryBipMatching.offline_gain_dominates_independent
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T03:47:55.120931+00:00
-- url     : https://prove2.me/submissions/2c54356f-2a7a-43b1-b9c5-6eaf5391395b

import Theorems.hex_3e.hex_f4.Thm_StationaryBipMatching_proposal_dominance

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open StationaryBipMatching DynStochMatching.Reward

theorem solution {m k : ℕ} (M : Market m k) (x : LPSol m k) (hx : M.IsTLPoffOptimal x) :
    let R := fun i => (M.offRate i / (M.patience i + ∑ l, M.onRate l * M.pOff x i l)).toNNReal
    (∑ j, ENNReal.ofReal (M.onRate j) * ∑' q : Fin m → ℕ,
      ENNReal.ofReal (∏ i, (poissonMeasure (R i)).real {q i}) * M.proposalGain (M.pOff x) j q).toEReal ≤
      M.gain (M.alg3Policy x) := by
  have hu : ∀ i, 0 < 1 - Real.exp (-(M.offRate i / M.patience i)) := fun i =>
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos (M.offRate_pos i) (M.patience_pos i))))
  have hp : ∀ i j, 0 ≤ M.pOff x i j ∧ M.pOff x i j ≤ 1 := by
    intro i j
    have he := hx.1.2.1 j {i}
    simp only [Finset.sum_singleton] at he
    refine ⟨div_nonneg (div_nonneg (hx.1.2.2.1 i j) (M.onRate_pos j).le) (hu i).le, ?_⟩
    exact (div_le_one (hu i)).mpr ((div_le_iff₀ (M.onRate_pos j)).mpr (by linarith [mul_comm (M.onRate j) (1 - Real.exp (-(M.offRate i / M.patience i)))]))
  exact proposal_dominance M (M.pOff x) hp
