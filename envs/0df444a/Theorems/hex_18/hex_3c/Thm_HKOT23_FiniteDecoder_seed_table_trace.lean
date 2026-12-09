-- Prove2me | Theorems.hex_18.hex_3c.Thm_HKOT23_FiniteDecoder_seed_table_trace
-- name    : HKOT23.FiniteDecoder.seed_table_trace
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T00:49:22.794791+00:00
-- url     : https://prove2.me/theorems/183c8307-eccb-56b4-85fb-fa7f610f5cb6
-- title:
--   Safe arithmetic trace for a finite binary-seed table
-- statement:
--   A table of integer entries indexed by Boolean words can be evaluated by a full binary decision tree whose leaves load constants and internal nodes test the sign of a seed register. The trace size is twice the table size minus one. Its arithmetic is exact and preserves the original registers.
-- source:
--   Physical and arithmetic implementation of the finite tomography protocol in https://arxiv.org/abs/2302.14066, Appendix C

import Mathlib
import Definitions.hex_68.hex_65.Def_Section5Verified_HermiteArithmetic

set_option autoImplicit false
set_option linter.all false

open Section5Verified.HermiteArithmetic

theorem HKOT23.FiniteDecoder.seed_table_trace (h : ℕ) (table : (Fin h → Bool) → ℤ) (bits : Fin h → ℕ)
    (r w : ℕ) (hb : ∀ i, bits i < r) (ht : ∀ x, (table x).natAbs < 2^w) :
    ∃ (code : List Instruction) (out : ℕ),
      code.length+1 = 2*2^h ∧ out < r+code.length ∧
        ∀ u : ℕ → ℤ, safe w u code ∧ (∀ j < r, run u code j = u j) ∧
          run u code out = table (fun i => decide (u (bits i) < 0)) := by sorry
