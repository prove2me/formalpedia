-- Prove2me | Theorems.hex_07.hex_6a.Thm_PvsNP_rule232_endpoint_from_nearest_equal_pair
-- name    : PvsNP.rule232_endpoint_from_nearest_equal_pair
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T21:24:18.989477+00:00
-- url     : https://prove2.me/theorems/076aa5b5-bcd2-56a1-a55a-a99ee4dc0ace
-- title:
--   The majority-rule endpoint is determined by the nearest stable pair
-- statement:
--   Iterate the elementary majority rule on a binary row $x$ on the integer line. Call a site stable in $x$ if it has the same bit as a neighbor. Query site $z$ at time $T$.
--
--   If no initially stable site is strictly closer than $T$, the result is the original bit at even $T$ and its complement at odd $T$. If a nearest initially stable site $j$ is at distance at most $T$, the result is $x(j)$. Both descriptions apply when the nearest distance equals $T$, and tied nearest sites agree.
--
--   The formula answers an endpoint query using the nearest occurrence of either equal adjacent pair.
-- source:
--   Henryk Fukś, Deterministic solution formulae for elementary CA rules, https://lie.ac.brocku.ca/~hfuks/solvableca.html, Rule 232. The nearest-pair formulation follows the same stable-block mechanism.

import Mathlib

set_option autoImplicit false

theorem PvsNP.rule232_endpoint_from_nearest_equal_pair (seed : ℤ → Bool) (state : ℕ → ℤ → Bool)
    (initial : ∀ i, state 0 i = seed i)
    (step : ∀ t i, state (t+1) i =
      if state t (i-1) = state t (i+1) then state t (i-1) else state t i)
    (T : ℕ) (z : ℤ) :
    let stable := fun i : ℤ => seed (i-1) = seed i ∨ seed (i+1) = seed i
    let clear := fun d : ℕ => ∀ j : ℤ, z - (d : ℤ) < j → j < z + (d : ℤ) → ¬ stable j
    (clear T → state T z = if T % 2 = 0 then seed z else !(seed z)) ∧
    (∀ d ≤ T, ∀ j : ℤ, (j = z - (d : ℤ) ∨ j = z + (d : ℤ)) →
      clear d → stable j → state T z = seed j) := by sorry
