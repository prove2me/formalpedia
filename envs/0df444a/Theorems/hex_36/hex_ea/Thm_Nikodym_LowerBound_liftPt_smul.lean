-- Prove2me | Theorems.hex_36.hex_ea.Thm_Nikodym_LowerBound_liftPt_smul
-- name    : Nikodym.LowerBound.liftPt_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:24:34.866196+00:00
-- url     : https://prove2.me/theorems/36ea22cc-b7b7-598f-aec0-ca465d146fc9
-- title:
--   Lower Bound: lift Pt smul
-- statement:
--   Blueprint F04: `liftPt` is compatible with scalars.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Basic.lean#L375-L378
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Basic.lean#L375-L378

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Algebra F K]
variable (K)

theorem Nikodym.LowerBound.liftPt_smul (a : F) (v : Fin d → F) :
    liftPt (K := K) (a • v) = algebraMap F K a • liftPt v := by sorry
