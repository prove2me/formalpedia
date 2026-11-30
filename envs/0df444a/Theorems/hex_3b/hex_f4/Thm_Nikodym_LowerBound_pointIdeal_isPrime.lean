-- Prove2me | Theorems.hex_3b.hex_f4.Thm_Nikodym_LowerBound_pointIdeal_isPrime
-- name    : Nikodym.LowerBound.pointIdeal_isPrime
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:47:57.175223+00:00
-- url     : https://prove2.me/theorems/3bf41836-0808-4b8d-a7ff-6ddd88286992
-- title:
--   Lower Bound: point Ideal is Prime
-- statement:
--   Blueprint F03: `𝔪ₓ` is a prime ideal.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Jets/Defs.lean#L70-L71
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Jets/Defs.lean#L70-L71

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {x : Fin d → K}

theorem Nikodym.LowerBound.pointIdeal_isPrime (x : Fin d → K) : (pointIdeal x).IsPrime := by sorry
