-- Prove2me | Theorems.hex_3b.hex_a4.Thm_Nikodym_LowerBound_hilbert_bot
-- name    : Nikodym.LowerBound.hilbert_bot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:55:14.374701+00:00
-- url     : https://prove2.me/theorems/3ba482f4-853e-59d8-8682-3b9b857b7685
-- title:
--   Lower Bound: hilbert bot
-- statement:
--   Blueprint F02: `H_{(0)}(t) = (t + d).choose d`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/Defs.lean#L116-L119
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/Defs.lean#L116-L119

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)} {t : ℕ}

theorem Nikodym.LowerBound.hilbert_bot (t : ℕ) :
    hilbert (⊥ : Ideal (MvPolynomial (Fin d) K)) t = (t + d).choose d := by sorry
