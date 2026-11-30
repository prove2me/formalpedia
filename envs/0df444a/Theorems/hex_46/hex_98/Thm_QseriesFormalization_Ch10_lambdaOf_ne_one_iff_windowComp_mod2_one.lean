-- Prove2me | Theorems.hex_46.hex_98.Thm_QseriesFormalization_Ch10_lambdaOf_ne_one_iff_windowComp_mod2_one
-- name    : QseriesFormalization.Ch10.lambdaOf_ne_one_iff_windowComp_mod2_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:33:47.668782+00:00
-- url     : https://prove2.me/theorems/46984589-8ee9-5c91-bc18-909c5dc8ef32
-- title:
--   Ch10: lambda Of ne one iff window Comp mod2 one
-- statement:
--   On a nonzero `F4` residue, avoiding discrete-log class one is exactly
--   oddness of the integral window coordinate.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_LNormalization.lean#L77-L129
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_LNormalization.lean#L77-L129

import Definitions.hex_1c.hex_2c.Def_QseriesFormalization_Ch10_SectorNormalization
import Definitions.hex_e5.hex_48.Def_QseriesFormalization_Ch10_SplitPrime
import Mathlib.Tactic
import Definitions.hex_9d.hex_cc.Def_QseriesFormalization_Ch10_LNormalization
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.lambdaOf_ne_one_iff_windowComp_mod2_one
    (x : PhiInt) (hx : toF4 x ≠ (0, 0)) :
    lambdaOf x ≠ 1 ↔ windowComp x % 2 = 1 := by sorry
