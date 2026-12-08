-- Prove2me | Theorems.hex_18.hex_3b.Thm_Prove2MeSteinerbergerSmallAverageNorm_optimal_cumulative_bound
-- name    : Prove2MeSteinerbergerSmallAverageNorm.optimal_cumulative_bound
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T03:46:27.271927+00:00
-- url     : https://prove2.me/theorems/183bca5d-1c27-55e2-a198-eeb455b7ac72
-- title:
--   Sharp cumulative growth with exponent 5/6
-- statement:
--   An eigenvalue-ordered real orthonormal Laplace eigenbasis on the round three-sphere has cumulative L¹ norm at most C·N^(5/6) for all N≥1. Every such basis has cumulative L¹ norm at least c·N^(5/6) for all N≥1. [Archived original source](https://web.archive.org/web/20250520163530id_/https://faculty.washington.edu/steinerb/openproblems.pdf#page=46) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/steinerberger-small-average-eigenfunction-norms/LOG-FREE.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/steinerberger-small-average-eigenfunction-norms/AUDIT.md)
-- source:
--   Stefan Steinerberger, Some Open Problems, §43, second question, in the March 31, 2026 revision and §46, p. 46 in the archived January 6, 2025 revision, https://web.archive.org/web/20250520163530id_/https://faculty.washington.edu/steinerb/openproblems.pdf#page=46

import Definitions.hex_2d.hex_81.Def_Prove2MeSteinerbergerSmallAverageNorm

open Prove2MeSteinerbergerSmallAverageNorm

open scoped BigOperators

theorem Prove2MeSteinerbergerSmallAverageNorm.optimal_cumulative_bound :
    (∃ degree : ℕ → ℕ, ∃ b : ℕ → Poly 3, OrderedEigenbasis degree b ∧
      ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
        cumulative b N ≤ C*(N : ℝ)^((5 : ℝ)/6)) ∧
    (∀ degree : ℕ → ℕ, ∀ b : ℕ → Poly 3, OrderedEigenbasis degree b →
      ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N →
        c*(N : ℝ)^((5 : ℝ)/6) ≤ cumulative b N) := by sorry
