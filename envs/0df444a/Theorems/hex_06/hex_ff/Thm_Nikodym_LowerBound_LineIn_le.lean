-- Prove2me | Theorems.hex_06.hex_ff.Thm_Nikodym_LowerBound_LineIn_le
-- name    : Nikodym.LowerBound.LineIn.le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:16:57.992068+00:00
-- url     : https://prove2.me/theorems/06ff7200-c57e-52ab-9eb3-b28749ec7acf
-- title:
--   Line In: le
-- statement:
--   Blueprint F04: `LineIn I b v` unfolds to `I ≤ λ_{b,v}`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Basic.lean#L250-L251
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Basic.lean#L250-L251

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)} {b v : Fin d → K}

theorem Nikodym.LowerBound.LineIn.le (h : LineIn I b v) : I ≤ lineIdeal b v := by sorry
