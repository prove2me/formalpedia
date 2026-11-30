-- Prove2me | Theorems.hex_03.hex_92.Thm_Nikodym_LowerBound_coeff_lowerPoly
-- name    : Nikodym.LowerBound.coeff_lowerPoly
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:48:03.825709+00:00
-- url     : https://prove2.me/theorems/0392c8e9-b160-519f-ac80-6ef7bca1d996
-- title:
--   Lower Bound: coeff lower Poly
-- statement:
--   Blueprint A04′: the coefficient of `X ^ k` in `lowerPoly k e` is `Δ / k!`: each of the `Δ`
--   shifted copies of `choosePoly k` contributes its leading coefficient `1 / k!`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Degree.lean#L72-L80
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Degree.lean#L72-L80

import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_bb.hex_45.Def_Nikodym_LowerBound_Algebra_HilbertPolynomial
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics
import Definitions.hex_7a.hex_93.Def_Nikodym_LowerBound_Algebra_Degree
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}

theorem Nikodym.LowerBound.coeff_lowerPoly (k : ℕ) {Δ : ℕ} (e : Fin Δ → ℕ) :
    (lowerPoly k e).coeff k = (Δ : ℚ) / k.factorial := by sorry
