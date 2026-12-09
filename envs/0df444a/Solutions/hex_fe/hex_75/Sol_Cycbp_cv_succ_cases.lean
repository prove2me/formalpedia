-- Prove2me | solution 1 for Cycbp.cv_succ_cases
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:42:14.689949+00:00
-- url     : https://prove2.me/submissions/637a9dcc-30db-41bb-92db-13f8ab0c999f

import Definitions.hex_25.hex_4d.Def_Cycbp_CyclePend
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.List.GetD
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

open Cycbp
universe u

/-- Consecutive residues: `cv (x+1)` is `cv x + 1`, or wraps from `k-1` to `0`. -/
theorem solution {k : ℕ} (hk : 0 < k) (x : ℤ) :
    (cv hk (x + 1)).val = (cv hk x).val + 1 ∨ ((cv hk x).val = k - 1 ∧ (cv hk (x + 1)).val = 0) := by
  have h1 := cv_val hk x
  have h2 := cv_val hk (x + 1)
  have hk' : (0 : ℤ) < k := by exact_mod_cast hk
  have hn := Int.emod_nonneg x (ne_of_gt hk')
  have hl := Int.emod_lt_of_pos x hk'
  have hd : x % k + k * (x / k) = x := Int.emod_add_mul_ediv x k
  by_cases hc : x % k + 1 < k
  · left
    have e : x + 1 = (x % k + 1) + k * (x / k) := by linarith
    have h3 : (x + 1) % k = x % k + 1 := by
      rw [e, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) hc]
    rw [h3] at h2
    generalize x % k = r at *
    omega
  · right
    have e : x + 1 = k * (x / k + 1) := by
      have : x % k + 1 = k := by omega
      rw [mul_add, mul_one]; linarith
    have h3 : (x + 1) % k = 0 := by rw [e, Int.mul_emod_right]
    rw [h3] at h2
    generalize x % k = r at *
    omega
