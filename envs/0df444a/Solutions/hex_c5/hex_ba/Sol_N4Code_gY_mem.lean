-- Prove2me | solution 1 for N4Code.gY_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:34:34.343393+00:00
-- url     : https://prove2.me/submissions/f24c3033-8031-45a1-95cc-867d425124dd

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_07.hex_7c.Thm_N4Code_gY1_or_gY4_or_gY5_iff
import Theorems.hex_a8.hex_10.Thm_N4Code_gY2_or_gY3_iff

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (dO dP : Word n → ℕ) (t : Fin n) (y : Word n)
    (h1 : dO (flipBit t y) ≤ dO y + 1) (h2 : dO y ≤ dO (flipBit t y) + 1)
    (h3 : dP (flipBit t y) ≤ dP y + 1) (h4 : dP y ≤ dP (flipBit t y) + 1) :
    gY1 dO dP t y ∨ gY2 dO dP t y ∨ gY3 dO dP t y ∨ gY4 dO dP t y ∨
      gY5 dO dP t y := by
  by_cases h : dO y ≤ min (dP y) (dP (flipBit t y))
  · have hA := (gY1_or_gY4_or_gY5_iff dO dP t y h1 h2 h3 h4).mpr h
    rcases hA with hy | hy | hy
    · exact Or.inl hy
    · exact Or.inr (Or.inr (Or.inr (Or.inl hy)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hy)))
  · have hB := (gY2_or_gY3_iff dO dP t y h1 h2 h3 h4).mpr (lt_of_not_ge h)
    rcases hB with hy | hy
    · exact Or.inr (Or.inl hy)
    · exact Or.inr (Or.inr (Or.inl hy))
end N4Code
