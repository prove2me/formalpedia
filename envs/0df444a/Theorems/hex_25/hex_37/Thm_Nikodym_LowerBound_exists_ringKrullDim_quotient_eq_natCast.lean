-- Prove2me | Theorems.hex_25.hex_37.Thm_Nikodym_LowerBound_exists_ringKrullDim_quotient_eq_natCast
-- name    : Nikodym.LowerBound.exists_ringKrullDim_quotient_eq_natCast
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:49:52.906017+00:00
-- url     : https://prove2.me/theorems/2537022d-a6f8-506d-8164-562ab2b9814c
-- title:
--   Lower Bound: exists ring Krull Dim quotient eq nat Cast
-- statement:
--   Blueprint A01 (6): the dimension of a prime quotient of the polynomial ring is a natural
--   number.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Dimension.lean#L332-L334
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Dimension.lean#L332-L334

import Mathlib
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Ideal
variable (K : Type*) [Field K] {d : ℕ} (I : Ideal (MvPolynomial (Fin d) K)) [I.IsPrime]

theorem Nikodym.LowerBound.exists_ringKrullDim_quotient_eq_natCast :
    ∃ n : ℕ, ringKrullDim (MvPolynomial (Fin d) K ⧸ I) = n := by sorry
