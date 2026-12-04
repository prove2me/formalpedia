-- Prove2me | Theorems.hex_11.hex_8a.Thm_LefebvreLemmas_geo_convex_sequence_le_chord
-- name    : LefebvreLemmas.geo_convex_sequence_le_chord
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:36:00.582579+00:00
-- url     : https://prove2.me/theorems/118a93eb-77ec-506f-be30-024a5cbcadb7
-- title:
--   Convex sequence below chord
-- statement:
--   Let $(a_k)_{k\ge0}$ be real with nondecreasing first differences, $a_{k+1}-a_k\le a_{k+2}-a_{k+1}$ for all $k$. Then for $0\le k\le n$,
--   $$n\,a_k\le (n-k)\,a_0+k\,a_n ,$$
--   i.e. $a_k$ lies below the chord joining $(0,a_0)$ and $(n,a_n)$ (discrete maximum principle for convex sequences).
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original formalization; folklore (discrete convexity).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- A discretely convex sequence lies below its chords: if `a (k+1) - a k ≤ a (k+2) - a (k+1)` for all `k`, then `n a_k ≤ (n - k) a_0 + k a_n` for `k ≤ n`. -/
theorem geo_convex_sequence_le_chord (a : ℕ → ℝ) (ha : ∀ k, a (k + 1) - a k ≤ a (k + 2) - a (k + 1)) (n k : ℕ)
    (hk : k ≤ n) : (n : ℝ) * a k ≤ ((n : ℝ) - k) * a 0 + k * a n := by
  sorry

end LefebvreLemmas
