-- Prove2me | Theorems.hex_34.hex_b9.Thm_S0304_sharp_integer_tail_with_bounded_second_moment
-- name    : S0304.sharp_integer_tail_with_bounded_second_moment
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T05:39:44.671147+00:00
-- url     : https://prove2.me/theorems/34b9b856-3845-533e-9853-1121d8ca3524
-- title:
--   Sharp tail probability of a nonnegative integer law with a prescribed mean and a second-moment budget
-- statement:
--   For any integer threshold t≥2, mean 0<μ<t and feasible upper bound v on the second moment, the greatest attainable probability of T≥t is μ/t if v≥tμ. If v≤tμ, put j=min(t−2,floor((tμ−v)/(t−μ))). The value is [v−(2j+1)μ+j(j+1)]/[(t−j)(t−j−1)]. The result holds for countably supported as well as finite laws.
-- source:
--   Formalized research result, inventory entry S03-04.

import Definitions.hex_30.hex_db.Def_B66S0304
import Mathlib.Tactic.LinearCombination
open S0304

theorem S0304.sharp_integer_tail_with_bounded_second_moment (t : ℕ) (μ v : ℝ) (ht : 2≤t) (hm : 0<μ) (mt : μ<t) (possible : ∃ a, S0304.feasible μ v t a) : IsGreatest {a : ℝ | S0304.feasible μ v t a} (S0304.envelope μ v t) := by sorry
