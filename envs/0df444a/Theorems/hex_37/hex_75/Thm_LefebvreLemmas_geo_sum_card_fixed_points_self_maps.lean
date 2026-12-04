-- Prove2me | Theorems.hex_37.hex_75.Thm_LefebvreLemmas_geo_sum_card_fixed_points_self_maps
-- name    : LefebvreLemmas.geo_sum_card_fixed_points_self_maps
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:36:04.741388+00:00
-- url     : https://prove2.me/theorems/3775b871-017d-54ce-b3c7-84d1062f7262
-- title:
--   Expected fixed points random map
-- statement:
--   For $n\ge1$,
--   $$\sum_{f:[n]\to[n]}\#\{i\in[n]: f(i)=i\}=n^n,$$
--   so the expected number of fixed points of a uniformly random map $[n]\to[n]$ is $1$ (each $i$ is fixed with probability $1/n$).
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original formalization; folklore (linearity of expectation).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- Summed over all `n^n` self-maps `f` of `Fin n` (`n ≥ 1`), the number of fixed points totals `n^n`: a uniformly random map `[n] → [n]` has on average exactly one fixed point. -/
theorem geo_sum_card_fixed_points_self_maps (n : ℕ) (hn : 0 < n) :
    ∑ f : Fin n → Fin n, (Finset.univ.filter (fun i => f i = i)).card = n ^ n := by
  sorry

end LefebvreLemmas
