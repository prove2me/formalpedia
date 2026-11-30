-- Prove2me | Theorems.hex_34.hex_2d.Thm_NUS_key_inequality
-- name    : NUS.key_inequality
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:30:21.405273+00:00
-- url     : https://prove2.me/theorems/342d8a7d-1dae-4958-8e52-27ebe1f7675e
-- title:
--   NUS: key inequality
-- statement:
--   **The Section 5 determinant bound.**  In a unimodular coordinate system adapted to
--   the primitive pivots of Proposition 4.1, `K − 1` further collision rows have their
--   images in the core; Lemma 1.3 makes the resulting maximal minor a nonzero multiple of
--   `p`, while Hadamard's inequality bounds it by `(4M)^{K-1}` with `M = n^{O(1)}`.
--   Taking logarithms gives the displayed inequality.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Main.lean#L45-L50
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Main.lean#L45-L50

import Definitions.hex_d3.hex_9a.Def_NUSLean_FinalDeterminant
import Definitions.hex_fd.hex_26.Def_NUSLean_Main
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.key_inequality :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p n : ℕ) (_ : Fact p.Prime) (S : MinimalNUS p n) (_ : S.Pairing),
        64 ≤ p →
        Real.log p ≤ C * (Real.sqrt n + n / Real.log p) * Real.log n := by sorry
