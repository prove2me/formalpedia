-- Prove2me | Theorems.hex_22.hex_a0.Thm_QseriesFormalization_Ch10_eps1_notCongOne
-- name    : QseriesFormalization.Ch10.eps1_notCongOne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:39:14.236467+00:00
-- url     : https://prove2.me/theorems/22a01b39-2a29-56f2-ac68-7cb8245c946b
-- title:
--   Ch10: eps1 not Cong One
-- statement:
--   The Ch10 construction uses the eps1 not Cong One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_NormTheta_Algebra.lean#L163-L167
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_NormTheta_Algebra.lean#L163-L167

import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs
import Definitions.hex_c3.hex_25.Def_QseriesFormalization_Ch10_NormTheta_Algebra
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.eps1_notCongOne :
    ¬ PhiInt.phiDvd c_2sqrt5 (epsMul ⟨1, 0⟩ - ⟨1, 0⟩) := by sorry
