-- Prove2me | Theorems.hex_2f.hex_b6.Thm_WilsonFactorials_exception_nine
-- name    : WilsonFactorials.exception_nine
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:11:39.721764+00:00
-- url     : https://prove2.me/theorems/2fb6de9c-af82-5c71-b409-5f908c6ca64d
-- title:
--   The exception n = 9: 8!! is 6 mod 9
-- statement:
--   $8!! = 8 \cdot 6 \cdot 4 \cdot 2 = 384 \equiv 6 \pmod 9$; in particular $9 \nmid 8!!$.
--
--   _Role:_ shows that the bound $n > 9$ in `composite_double` (Aebi–Cairns, Theorem 6) cannot be lowered.
--
--   Source: C. Aebi and G. Cairns, *Generalizations of Wilson's theorem for double-, hyper-, sub- and superfactorials*, arXiv:1302.3676. Lean proof by Rasmus Østergaard, with assistance from ChatGPT.
-- source:
--   C. Aebi and G. Cairns, Generalizations of Wilson's theorem for double-, hyper-, sub- and superfactorials, https://arxiv.org/abs/1302.3676, Theorem 6 (the exception n = 9)

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.NumberTheory.Wilson
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Data.Nat.Factorial.SuperFactorial
import Definitions.hex_fd.hex_26.Def_WilsonFactorials

open Nat Finset

theorem WilsonFactorials.exception_nine : doubleFactorial 8 % 9 = 6 := by sorry
