-- Prove2me | solution 1 for CatalyticSorting494.Sorting.fast_catalytic_sorting
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:22:38.44663+00:00
-- url     : https://prove2.me/submissions/2ef75afe-acb4-4b18-bda2-7df2d4280caf

import Definitions.hex_33.hex_c7.Def_CS494X_TOP2

open Filter Topology
open CatalyticSorting494.Sorting

theorem solution :
    ∃ (M : Machine) (c : ℕ → ℕ → ℕ) (A k : ℕ) (ε : ℕ → ℝ),
      Tendsto ε atTop (𝓝 0) ∧
      ∀ n b : ℕ, 0 < n → 0 < b →
        ((c n b : ℝ) ≤ A * b * (n : ℝ) ^ (1 + ε n) * (Nat.log 2 (n * b + 1) : ℝ) ^ k) ∧
        ∀ keys : List ℕ, IsKeyList n b keys →
          ∀ z : List Bool, z.length = c n b →
            ComputesWithin M (encodeKeys n b keys) z (sortedOutput b keys)
              (A * b * (n : ℝ) ^ (1 + ε n))
              (A * Nat.log 2 (n + b)) :=
  CS494S.fast_sort_main
