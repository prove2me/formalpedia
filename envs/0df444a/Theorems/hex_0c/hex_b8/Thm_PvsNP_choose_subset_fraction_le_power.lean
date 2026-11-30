-- Prove2me | Theorems.hex_0c.hex_b8.Thm_PvsNP_choose_subset_fraction_le_power
-- name    : PvsNP.choose_subset_fraction_le_power
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-27T23:25:34.440975+00:00
-- url     : https://prove2.me/theorems/0cb8bd7c-cd6f-451b-9166-f858d625cdeb
-- title:
--   Sampling only good elements without replacement
-- statement:
--   For natural numbers good ≤ total and any number of draws, the number of draw-sized subsets of good elements times total to the draw power is at most the number of draw-sized subsets of all elements times good to the draw power. With positive denominators this compares the probability of all-good draws without and with replacement.
-- source:
--   Elementary hypergeometric comparison by descending factorials.

import Lean.Elab.Tactic.Omega
import Mathlib.Data.Nat.Choose.Basic

set_option autoImplicit false

theorem PvsNP.choose_subset_fraction_le_power (good total draws : ℕ) (sizes : good ≤ total) :
    good.choose draws * total ^ draws ≤ total.choose draws * good ^ draws := by sorry
