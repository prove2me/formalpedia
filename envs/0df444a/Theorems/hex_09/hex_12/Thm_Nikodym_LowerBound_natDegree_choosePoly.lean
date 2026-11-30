-- Prove2me | Theorems.hex_09.hex_12.Thm_Nikodym_LowerBound_natDegree_choosePoly
-- name    : Nikodym.LowerBound.natDegree_choosePoly
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:27:57.009456+00:00
-- url     : https://prove2.me/theorems/091271f2-28b0-540f-8fa2-7f94682d2575
-- title:
--   Lower Bound: nat Degree choose Poly
-- statement:
--   Blueprint A03: `choosePoly d` has degree `d`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Interface.lean#L244-L246
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Interface.lean#L244-L246

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}

theorem Nikodym.LowerBound.natDegree_choosePoly (d : ℕ) : (choosePoly d).natDegree = d := by sorry
