-- Prove2me | Theorems.hex_1b.hex_5f.Thm_Noba2021_Bridges_finiteDiscountedLedger
-- name    : Noba2021.Bridges.finiteDiscountedLedger
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:20:05.132502+00:00
-- url     : https://prove2.me/theorems/1b5f4eeb-bb52-5647-96a9-6939da009e8b
-- title:
--   Finite-grid discounted verification ledger
-- statement:
--   Sum the one-step expected discounted inequalities, including initial cash and terminal reserve value.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators
set_option autoImplicit false

theorem Noba2021.Bridges.finiteDiscountedLedger (R₀ L₀ base terminal : ℝ) (N : ℕ)
    (w L R error : ℕ → ℝ)
    (hinitial : w 0 ≤ base-L₀+R₀)
    (hterminal : terminal ≤ w N)
    (hstep : ∀ n < N, w (n+1)-w n ≤ -L n+R n+error n) :
    L₀ + (∑ n ∈ Finset.range N, L n) -
      (R₀ + (∑ n ∈ Finset.range N, R n)) + terminal ≤
      base + ∑ n ∈ Finset.range N, error n := by sorry
