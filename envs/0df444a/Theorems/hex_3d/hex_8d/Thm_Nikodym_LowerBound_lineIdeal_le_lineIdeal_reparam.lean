-- Prove2me | Theorems.hex_3d.hex_8d.Thm_Nikodym_LowerBound_lineIdeal_le_lineIdeal_reparam
-- name    : Nikodym.LowerBound.lineIdeal_le_lineIdeal_reparam
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:48:42.068992+00:00
-- url     : https://prove2.me/theorems/3d8dce64-8108-5a05-913f-ecb29e3e718b
-- title:
--   Lower Bound: line Ideal le line Ideal reparam
-- statement:
--   Blueprint F04: `λ_{b,v} ≤ λ_{b + a v, c v}` for all `a c : K`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Basic.lean#L334-L337
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Basic.lean#L334-L337

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable (b v : Fin d → K)

theorem Nikodym.LowerBound.lineIdeal_le_lineIdeal_reparam (a c : K) :
    lineIdeal b v ≤ lineIdeal (b + a • v) (c • v) := by sorry
