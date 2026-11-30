-- Prove2me | Theorems.hex_02.hex_b1.Thm_Nikodym_LowerBound_map_pointIdeal_pow_le
-- name    : Nikodym.LowerBound.map_pointIdeal_pow_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:35:21.505736+00:00
-- url     : https://prove2.me/theorems/02b1ed01-c811-516b-b7a3-744d7e8e343a
-- title:
--   Lower Bound: map point Ideal pow le
-- statement:
--   Blueprint L01: the image of `𝔪_{b+av} ^ r` under `res_{b,v}` is contained in `(T - a)^r`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Jets.lean#L48-L52
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Jets.lean#L48-L52

import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_38.hex_68.Def_Nikodym_LowerBound_Lines_Jets
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}

theorem Nikodym.LowerBound.map_pointIdeal_pow_le (b v : Fin d → K) (a : K) (r : ℕ) :
    (pointIdeal (b + a • v) ^ r).map (lineRes b v : MvPolynomial (Fin d) K →+* Polynomial K) ≤
      Ideal.span {Polynomial.X - Polynomial.C a} ^ r := by sorry
