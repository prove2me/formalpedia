-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.AppB.h2_instance_counts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:42:55.691134+00:00
-- url     : https://prove2.me/submissions/9d10fb2a-62fb-41a7-8fda-5b4e5407739e

import Mathlib.Tactic

set_option autoImplicit false

theorem solution :
    -- Proposition B.1 at h = 2: d = 2^(h+2), k = 2d copies, L = 4d
    let h : ℕ := 2
    let d : ℕ := 2 ^ (h + 2)
    let k : ℕ := 2 * d
    let L : ℕ := 4 * d
    -- vertex count before padding, padding sets of size s = h + 2, and their number g
    let N : ℕ := 4 * d + 2 + k * (d + h * (11 * d + 1))
    let s : ℕ := h + 2
    let g : ℕ := N / (d - s) + 1
    let n : ℕ := N + g * s
    -- the shore X costs 2k = L = 64, has 2d((h+1)d - 2) = 1472 vertices and 2d(h+1) = 96 guide entries,
    -- and the whole instance has n = 15878 vertices, with more than n/d padding sources
    d = 16 ∧ 2 * k = L ∧ L = 64 ∧ 2 * d * ((h + 1) * d - 2) = 1472 ∧ 2 * d * (h + 1) = 96 ∧
      N = 11906 ∧ g = 993 ∧ n = 15878 ∧ n < g * d := by
  decide
