-- Prove2me | Theorems.hex_27.hex_21.Thm_Stein2026BC_corollary_4_1
-- name    : Stein2026BC.corollary_4_1
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:04:38.767785+00:00
-- url     : https://prove2.me/theorems/2721c36a-cef4-5d44-9a0f-1238a490987a
-- title:
--   Corollary 4.1: Theorem 4 dominates Theorem 3, gap (a - b)(1 - (a+b))^2/2
-- statement:
--   For b <= a the three-observation majority rule succeeds with probability at most that of Theorem 4, and the difference is (1/2)(a - b)(1 - (a + b))^2.
-- source:
--   J. D. Stein, The Blackwell-Cover Guessing Strategy for Arbitrary Probability Spaces - II, arXiv:2612.12502 (2026), Corollary 4.1

import Definitions.hex_f8.hex_18.Def_Stein2026BC_Defs
import Mathlib

namespace Stein2026BC

open Finset MeasureTheory Classical

theorem corollary_4_1 (a b : ℝ) (hab : b ≤ a) :
    threeMajority a b ≤ stay a b (bc a b) ∧
      stay a b (bc a b) - threeMajority a b = (1 / 2) * (a - b) * (1 - (a + b)) ^ 2 := by
  sorry

end Stein2026BC
