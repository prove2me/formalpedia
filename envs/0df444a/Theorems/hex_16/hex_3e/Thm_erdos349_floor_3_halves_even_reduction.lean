-- Prove2me | Theorems.hex_16.hex_3e.Thm_erdos349_floor_3_halves_even_reduction
-- name    : erdos349_floor_3_halves_even_reduction
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-19T04:17:39.5106+00:00
-- url     : https://prove2.me/theorems/163e7de1-6026-582a-b50b-6c704b3e6c4b
-- title:
--   Forbidden residue reduction for even floors of (3/2)^n
-- statement:
--   If an odd block of floors of x*(3/2)^i of length k+3 excludes landing at 1 mod 4 after k steps of m -> floor(3m/2) from floor(x/2)+1, and arbitrarily late dyadic seeds hit 1 mod 4, then infinitely many n have even floor((3/2)^n).

import Mathlib

theorem erdos349_floor_3_halves_even_reduction
    (block : ∀ (x : ℝ) (k : ℕ), (∀ i : ℕ, i ≤ k + 2 → Odd ⌊x * (3 / 2 : ℝ) ^ i⌋) →
      (fun m : ℤ => 3 * m / 2)^[k] (⌊x / 2⌋ + 1) % 4 ≠ 1)
    (hits : ∀ N : ℕ, ∃ n > N, ∃ k : ℕ, (fun m : ℤ => 3 * m / 2)^[k] (3 ^ n / 2 ^ (n + 1) + 1) % 4 = 1) :
    {n : ℕ | Even ⌊(3 / 2 : ℝ) ^ n⌋}.Infinite := by sorry
