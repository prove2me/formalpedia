-- Prove2me | Theorems.hex_2d.hex_e2.Thm_MasulloRH_factorial_grid_advances_at_first_failed_tail_test
-- name    : MasulloRH.factorial_grid_advances_at_first_failed_tail_test
-- status  : Open
-- author  : @scuba8684
-- created : 2026-11-30T03:09:50.058128+00:00
-- url     : https://prove2.me/theorems/2de252ec-9a92-599d-8821-5179e9a6cb57
-- title:
--   A larger factorial grid passes at the first failed Gaussian tail test
-- statement:
--   For a factorial grid of order at least four, consider the first Gaussian Gram test at or above tolerance index 32,000,000,000 at which the grid fails. Find a strictly larger factorial grid that passes at that first failed index. A grid that fails the very first tail test qualifies without earlier tail tests.
-- source:
--   Boundary form of the factorial Gram tail problem https://prove2.me/theorems/1fbfafe0-7fb4-51c0-aaa1-cf61275c8a5e . Existence of each first failed tail test follows from https://prove2.me/theorems/f25f4ad7-aa6d-4dc5-a729-85319c259607 .

import Definitions.hex_2a.hex_38.Def_MasulloRH_RationalThetaGrid
open MasulloRH.RationalThetaGrid

theorem MasulloRH.factorial_grid_advances_at_first_failed_tail_test :
    ∀ n : ℕ, 4 ≤ n → ∀ j : ℕ, 32000000000 ≤ j →
      ¬ passes j n →
      (∀ i : ℕ, 32000000000 ≤ i → i < j → passes i n) →
      ∃ m : ℕ, n < m ∧ passes j m := by sorry
