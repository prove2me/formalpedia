-- Prove2me | Theorems.hex_3b.hex_7b.Thm_Nikodym_LowerBound_LineIn_mono
-- name    : Nikodym.LowerBound.LineIn.mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:27:30.488067+00:00
-- url     : https://prove2.me/theorems/3b7bdb10-3b2a-52b4-913b-22b499d82a9b
-- title:
--   Line In: mono
-- statement:
--   Blueprint F04: lines on `I` are lines on every smaller ideal.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Basic.lean#L254-L256
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Basic.lean#L254-L256

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)} {b v : Fin d → K}

theorem Nikodym.LowerBound.LineIn.mono {J : Ideal (MvPolynomial (Fin d) K)} (hJI : J ≤ I) (h : LineIn I b v) :
    LineIn J b v := by sorry
