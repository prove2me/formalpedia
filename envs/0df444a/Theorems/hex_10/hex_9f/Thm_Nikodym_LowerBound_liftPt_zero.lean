-- Prove2me | Theorems.hex_10.hex_9f.Thm_Nikodym_LowerBound_liftPt_zero
-- name    : Nikodym.LowerBound.liftPt_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:14:36.000231+00:00
-- url     : https://prove2.me/theorems/109fd59f-5045-557e-b9a3-33e715138c20
-- title:
--   Lower Bound: lift Pt zero
-- statement:
--   Blueprint F04: `liftPt 0 = 0`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Basic.lean#L382-L384
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Basic.lean#L382-L384

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Algebra F K]
variable (K)

theorem Nikodym.LowerBound.liftPt_zero : liftPt (K := K) (0 : Fin d → F) = 0 := by sorry
