-- Prove2me | Theorems.hex_0b.hex_9c.Thm_QseriesFormalization_Ch10_D_bound_r
-- name    : QseriesFormalization.Ch10.D_bound_r
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:40:45.176468+00:00
-- url     : https://prove2.me/theorems/0b9cb993-de5f-595d-8d24-ecf08b82a0eb
-- title:
--   Ch10: D bound r
-- statement:
--   The Ch10 construction uses the D bound r property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_NormTheta_Coeff.lean#L54-L60
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_NormTheta_Coeff.lean#L54-L60

import Definitions.hex_c3.hex_25.Def_QseriesFormalization_Ch10_NormTheta_Algebra
import Definitions.hex_20.hex_56.Def_QseriesFormalization_Ch10_NormTheta_Coeff
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.D_bound_r (k r : Int) (hk : k < 0) (hr : r < 0) (hE : E k r = ↑N) :
    -(2 * ↑N + 2) ≤ r := by sorry
