-- Prove2me | solution 1 for MetricTSPSublinear.cell_count_losses
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:08:56.803859+00:00
-- url     : https://prove2.me/submissions/afd95e66-d761-4ea8-8961-20fd7745d245

import Mathlib

theorem solution (Mhat a : ℝ) (ha : 0 < a) :
    (∀ n : ℝ, 0 < n →
      12 * (Mhat * n ^ (-1 + a / 10)) * (Mhat / (Mhat * n ^ (-1 + a / 2)) + n ^ (1 - a)) =
        12 * Mhat * (n ^ (-(2 * a / 5)) + n ^ (-(9 * a / 10))) ∧
      n ^ (1 - a) * (Mhat * n ^ (-1 + a / 2)) = Mhat * n ^ (-(a / 2))) ∧
    Filter.Tendsto (fun n : ℕ => 12 * Mhat * ((n : ℝ) ^ (-(2 * a / 5)) + (n : ℝ) ^ (-(9 * a / 10))))
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun n : ℕ => Mhat * (n : ℝ) ^ (-(a / 2))) Filter.atTop (nhds 0) := by
  have lim : ∀ c : ℝ, 0 < c → Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (-c)) Filter.atTop (nhds 0) :=
    fun c hc => (tendsto_rpow_neg_atTop hc).comp tendsto_natCast_atTop_atTop
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    constructor
    · by_cases hM : Mhat = 0
      · subst hM; simp
      · have hp : 0 < n ^ (-1 + a / 2) := Real.rpow_pos_of_pos hn _
        have e1 : Mhat / (Mhat * n ^ (-1 + a / 2)) = n ^ (-(-1 + a / 2)) := by
          rw [Real.rpow_neg hn.le]; field_simp
        rw [e1, mul_add]
        have e2 : n ^ (-1 + a / 10) * n ^ (-(-1 + a / 2)) = n ^ (-(2 * a / 5)) := by
          rw [← Real.rpow_add hn]; ring_nf
        have e3 : n ^ (-1 + a / 10) * n ^ (1 - a) = n ^ (-(9 * a / 10)) := by
          rw [← Real.rpow_add hn]; ring_nf
        calc 12 * (Mhat * n ^ (-1 + a / 10)) * n ^ (-(-1 + a / 2)) +
              12 * (Mhat * n ^ (-1 + a / 10)) * n ^ (1 - a)
            = 12 * Mhat * (n ^ (-1 + a / 10) * n ^ (-(-1 + a / 2)) + n ^ (-1 + a / 10) * n ^ (1 - a)) := by
              ring
          _ = _ := by rw [e2, e3]
    · have e : n ^ (1 - a) * n ^ (-1 + a / 2) = n ^ (-(a / 2)) := by
        rw [← Real.rpow_add hn]; ring_nf
      calc n ^ (1 - a) * (Mhat * n ^ (-1 + a / 2)) = Mhat * (n ^ (1 - a) * n ^ (-1 + a / 2)) := by ring
        _ = _ := by rw [e]
  · have := ((lim (2 * a / 5) (by positivity)).add (lim (9 * a / 10) (by positivity))).const_mul (12 * Mhat)
    simpa using this
  · simpa using (lim (a / 2) (by positivity)).const_mul Mhat
