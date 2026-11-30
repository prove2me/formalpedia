-- Prove2me | Theorems.hex_3e.hex_ca.Thm_NUS_numeric_reduction
-- name    : NUS.numeric_reduction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:29:57.387159+00:00
-- url     : https://prove2.me/theorems/3eca692b-8b8c-4835-af59-04cff5e6e265
-- title:
--   NUS: numeric reduction
-- statement:
--   **The closing arithmetic of Section 5.**  If `X = log p` satisfies
--   `X ≤ C(√n + n/X)·log n`, then `n ≫ (X / log X)²`.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Main.lean#L54-L133
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Main.lean#L54-L133

import Definitions.hex_d3.hex_9a.Def_NUSLean_FinalDeterminant
import Definitions.hex_fd.hex_26.Def_NUSLean_Main
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.numeric_reduction (C : ℝ) (hC : 0 < C) :
    ∃ c : ℝ, 0 < c ∧ ∀ p n : ℕ, 64 ≤ p → 2 ≤ n →
      Real.log p ≤ C * (Real.sqrt n + n / Real.log p) * Real.log n →
      c * (Real.log p / Real.log (Real.log p)) ^ 2 ≤ n := by sorry
