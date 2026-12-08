-- Prove2me | Theorems.hex_16.hex_97.Thm_Prove2MeSteinerbergerSmallAverageNorm_two_sphere_bound
-- name    : Prove2MeSteinerbergerSmallAverageNorm.two_sphere_bound
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T03:48:24.973651+00:00
-- url     : https://prove2.me/theorems/16974f48-079b-5b3e-97ef-9e75c15de439
-- title:
--   Sharp cumulative growth with exponent 7/8 on the two-sphere
-- statement:
--   An ordered real orthonormal Laplace eigenbasis on the round two-sphere has cumulative L¹ norm at most C·N^(7/8) for all N≥1, and every such basis has cumulative L¹ norm at least c·N^(7/8) for all N≥1. [Two-sphere proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/steinerberger-small-average-eigenfunction-norms/TWO-SPHERE.md) [Archived original source](https://web.archive.org/web/20250520163530id_/https://faculty.washington.edu/steinerb/openproblems.pdf#page=46) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/steinerberger-small-average-eigenfunction-norms/LOG-FREE.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/steinerberger-small-average-eigenfunction-norms/AUDIT.md)
-- source:
--   Stefan Steinerberger, Some Open Problems, §43, second question, in the March 31, 2026 revision and §46, p. 46 in the archived January 6, 2025 revision, https://web.archive.org/web/20250520163530id_/https://faculty.washington.edu/steinerb/openproblems.pdf#page=46

import Definitions.hex_2d.hex_81.Def_Prove2MeSteinerbergerSmallAverageNorm

open Prove2MeSteinerbergerSmallAverageNorm

open scoped BigOperators

theorem Prove2MeSteinerbergerSmallAverageNorm.two_sphere_bound :
    (∃ degree : ℕ → ℕ, ∃ b : ℕ → Poly 2, OrderedEigenbasis degree b ∧
      ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
        cumulative b N ≤ C*(N : ℝ)^((7 : ℝ)/8)) ∧
    (∀ degree : ℕ → ℕ, ∀ b : ℕ → Poly 2, OrderedEigenbasis degree b →
      ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N →
        c*(N : ℝ)^((7 : ℝ)/8) ≤ cumulative b N) := by sorry
