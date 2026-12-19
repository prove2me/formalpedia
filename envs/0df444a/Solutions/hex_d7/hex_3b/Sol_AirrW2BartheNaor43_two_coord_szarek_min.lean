-- Prove2me | solution 1 for AirrW2BartheNaor43.two_coord_szarek_min
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-19T08:49:58.015988+00:00
-- url     : https://prove2.me/submissions/e5d6091c-725f-4759-93ca-643f41629eb8

import Mathlib
import Definitions.hex_5f.hex_bb.Def_AirrW2BartheNaor43

set_option autoImplicit false

open Real Finset MeasureTheory
open AirrW2BartheNaor43

namespace AirrW2BartheNaor43

theorem main (p a1 a2 : ℝ) (hp : 2 ≤ p) (hunit : a1 ^ 2 + a2 ^ 2 = 1) :
    (2 : ℝ) ^ (1 / p - 1 / 2) ≤ (|a1| ^ p + |a2| ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hq : 1 ≤ p / 2 := by linarith
  have hconv := (convexOn_rpow hq).2 (Set.mem_Ici.2 (sq_nonneg a1)) (Set.mem_Ici.2 (sq_nonneg a2))
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have e : ∀ x : ℝ, (x ^ 2) ^ (p / 2) = |x| ^ p := by
    intro x
    rw [← sq_abs x, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    congr 1
    push_cast; ring
  rw [e, e] at hconv
  have hsum : 1 / 2 * a1 ^ 2 + 1 / 2 * a2 ^ 2 = 1 / 2 := by linarith
  rw [hsum] at hconv
  have h1 : (2 : ℝ) ^ (1 - p / 2) ≤ |a1| ^ p + |a2| ^ p := by
    have : (2 : ℝ) ^ (1 - p / 2) = 2 * (1 / 2) ^ (p / 2) := by
      rw [Real.rpow_sub (by norm_num), Real.rpow_one, Real.div_rpow (by norm_num) (by norm_num),
        Real.one_rpow, Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
      field_simp
    rw [this]; linarith
  have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0:ℝ) ≤ 1 / p)
  have h3 : ((2 : ℝ) ^ (1 - p / 2)) ^ (1 / p) = 2 ^ (1 / p - 1 / 2) := by
    rw [← Real.rpow_mul (by norm_num)]
    congr 1
    field_simp
  rw [h3] at h2
  exact h2

end AirrW2BartheNaor43

theorem solution (p a1 a2 : ℝ) (hp : 2 ≤ p) (hunit : a1 ^ 2 + a2 ^ 2 = 1) :
    (2 : ℝ) ^ (1 / p - 1 / 2) ≤ (|a1| ^ p + |a2| ^ p) ^ (1 / p) :=
  AirrW2BartheNaor43.main p a1 a2 hp hunit
