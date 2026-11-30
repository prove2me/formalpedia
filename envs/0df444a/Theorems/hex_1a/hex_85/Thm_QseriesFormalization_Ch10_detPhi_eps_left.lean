-- Prove2me | Theorems.hex_1a.hex_85.Thm_QseriesFormalization_Ch10_detPhi_eps_left
-- name    : QseriesFormalization.Ch10.detPhi_eps_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:48:42.53379+00:00
-- url     : https://prove2.me/theorems/1a85c2b7-a870-59ac-9303-40282ee774e5
-- title:
--   Ch10: det Phi eps left
-- statement:
--   The Ch10 construction uses the det Phi eps left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_ShintaniSector.lean#L45-L49
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_ShintaniSector.lean#L45-L49

import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs
import Definitions.hex_11.hex_38.Def_QseriesFormalization_Ch10_EmbeddingSigns
import Mathlib.Data.ZMod.Basic
import Definitions.hex_ce.hex_0f.Def_QseriesFormalization_Ch10_ShintaniSector
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.detPhi_eps_left (u v : PhiInt) :
    detPhi (PhiInt.eps * u) v =
      (u.a + u.b) * v.b - (u.a + 2 * u.b) * v.a := by sorry
