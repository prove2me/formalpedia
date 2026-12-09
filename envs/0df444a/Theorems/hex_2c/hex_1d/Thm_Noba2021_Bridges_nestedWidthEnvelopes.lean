-- Prove2me | Theorems.hex_2c.hex_1d.Thm_Noba2021_Bridges_nestedWidthEnvelopes
-- name    : Noba2021.Bridges.nestedWidthEnvelopes
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:46:37.201541+00:00
-- url     : https://prove2.me/theorems/2c1d3a15-6ac6-579d-b9a5-9f653bc21c76
-- title:
--   Converging positive widths admit shrinking monotone enclosing bands
-- statement:
--   Use the decreasing supremum of the remaining absolute errors.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open Set Filter
open scoped Topology
set_option autoImplicit false

theorem Noba2021.Bridges.nestedWidthEnvelopes (w : ℝ) (hw : 0 < w) (s : ℕ → ℝ)
    (hs : Tendsto s atTop (𝓝 w)) (hpos : ∀ n, w/2 ≤ s n) :
    ∃ a b : ℕ → ℝ, Monotone a ∧ Antitone b ∧
      (∀ n, w/2 ≤ a n ∧ a n ≤ w ∧ a n ≤ s n ∧ w ≤ b n ∧ s n ≤ b n) ∧
      Tendsto (fun n => b n-a n) atTop (𝓝 0) := by sorry
