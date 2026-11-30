-- Prove2me | Theorems.hex_26.hex_5f.Thm_Nikodym_LowerBound_map_pointIdeal_le
-- name    : Nikodym.LowerBound.map_pointIdeal_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:34:54.440664+00:00
-- url     : https://prove2.me/theorems/265f7c5c-cf72-4f29-b0a4-b7ede494dd31
-- title:
--   Lower Bound: map point Ideal le
-- statement:
--   Blueprint L01: the image of `𝔪_{b+av}` under `res_{b,v}` is contained in the principal ideal
--   `(T - a)`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Jets.lean#L36-L45
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Jets.lean#L36-L45

import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_38.hex_68.Def_Nikodym_LowerBound_Lines_Jets
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}

theorem Nikodym.LowerBound.map_pointIdeal_le (b v : Fin d → K) (a : K) :
    (pointIdeal (b + a • v)).map (lineRes b v : MvPolynomial (Fin d) K →+* Polynomial K) ≤
      Ideal.span {Polynomial.X - Polynomial.C a} := by sorry
