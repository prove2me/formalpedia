-- Prove2me | Theorems.hex_31.hex_94.Thm_Nikodym_card_compl_pow_mul_card_le
-- name    : Nikodym.card_compl_pow_mul_card_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:31:22.303355+00:00
-- url     : https://prove2.me/theorems/31948eaf-75cf-51b9-91e6-314bef253d58
-- title:
--   Nikodym: card compl pow mul card le
-- statement:
--   **Lower bound, integer form** (blueprint node C10).  Every Nikodym set `N ⊆ F^d`, `d ≥ 2`,
--   satisfies `|F^d \ N| ^ (2 ^ (d - 1)) · q ≤ (8 d ^ 2 + 1) ^ (2 ^ (d - 1)) · q ^ (d · 2 ^ (d - 1))`,
--   where `q = |F|`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Main.lean#L44-L47
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Main.lean#L44-L47

import Definitions.hex_71.hex_96.Def_Nikodym_Definition
import Definitions.hex_98.hex_72.Def_Nikodym_LowerBound_Main
import Definitions.hex_60.hex_49.Def_Nikodym_LowerBound_Algebra_Assembly
import Definitions.hex_bd.hex_c1.Def_Nikodym_Construction_Main
import Definitions.hex_f1.hex_5e.Def_Nikodym_Main
set_option autoImplicit true
open Real
open Nikodym
variable {F : Type*} [Field F] [Fintype F] {d : ℕ}

theorem Nikodym.card_compl_pow_mul_card_le (hd : 2 ≤ d) (N : Finset (Fin d → F)) (hN : IsNikodym N) :
    (Fintype.card F ^ d - N.card) ^ 2 ^ (d - 1) * Fintype.card F ≤
      (8 * d ^ 2 + 1) ^ 2 ^ (d - 1) * Fintype.card F ^ (d * 2 ^ (d - 1)) := by sorry
