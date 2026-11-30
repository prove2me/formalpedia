-- Prove2me | Theorems.hex_05.hex_9d.Thm_Nikodym_LowerBound_lineIdeal_eq_of_reparam
-- name    : Nikodym.LowerBound.lineIdeal_eq_of_reparam
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:41:50.906721+00:00
-- url     : https://prove2.me/theorems/059d9b15-6a73-4be7-a59b-7a0cf378e10f
-- title:
--   Lower Bound: line Ideal eq of reparam
-- statement:
--   Blueprint F04: `λ_{b + a v, c v} = λ_{b,v}` for `c ≠ 0`: the line ideal only depends on the
--   affine line, not on its parametrization.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Basic.lean#L341-L349
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Basic.lean#L341-L349

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable (b v : Fin d → K)

theorem Nikodym.LowerBound.lineIdeal_eq_of_reparam (a c : K) (hc : c ≠ 0) :
    lineIdeal (b + a • v) (c • v) = lineIdeal b v := by sorry
