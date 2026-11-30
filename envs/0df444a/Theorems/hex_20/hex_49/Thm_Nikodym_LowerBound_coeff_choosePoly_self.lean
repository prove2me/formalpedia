-- Prove2me | Theorems.hex_20.hex_49.Thm_Nikodym_LowerBound_coeff_choosePoly_self
-- name    : Nikodym.LowerBound.coeff_choosePoly_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:48:51.699238+00:00
-- url     : https://prove2.me/theorems/2049397f-15bc-4ca3-bc44-7332cdff3c41
-- title:
--   Lower Bound: coeff choose Poly self
-- statement:
--   Blueprint A04′: the coefficient of `X ^ k` in `choosePoly k` is `1 / k!`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Degree.lean#L66-L68
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Degree.lean#L66-L68

import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_bb.hex_45.Def_Nikodym_LowerBound_Algebra_HilbertPolynomial
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics
import Definitions.hex_7a.hex_93.Def_Nikodym_LowerBound_Algebra_Degree
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}

theorem Nikodym.LowerBound.coeff_choosePoly_self (k : ℕ) : (choosePoly k).coeff k = (k.factorial : ℚ)⁻¹ := by sorry
