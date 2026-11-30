-- Prove2me | Theorems.hex_45.hex_c2.Thm_QseriesFormalization_Ch10_detPhi_self_star
-- name    : QseriesFormalization.Ch10.detPhi_self_star
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:02:28.909464+00:00
-- url     : https://prove2.me/theorems/45c2597e-1cc2-59f9-a89b-55fa91b3a92e
-- title:
--   Ch10: det Phi self star
-- statement:
--   The Ch10 construction uses the det Phi self star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeClassDistinct.lean#L41-L44
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeClassDistinct.lean#L41-L44

import Definitions.hex_84.hex_2b.Def_QseriesFormalization_Ch10_PrimeClassBridge
import Mathlib.Tactic
import Definitions.hex_e2.hex_10.Def_QseriesFormalization_Ch10_PrimeClassDistinct
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.detPhi_self_star (x : PhiInt) :
    detPhi x (PhiInt.star x) = -x.b * Tr x := by sorry
