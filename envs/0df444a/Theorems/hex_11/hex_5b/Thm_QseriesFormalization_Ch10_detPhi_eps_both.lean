-- Prove2me | Theorems.hex_11.hex_5b.Thm_QseriesFormalization_Ch10_detPhi_eps_both
-- name    : QseriesFormalization.Ch10.detPhi_eps_both
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:51:55.665672+00:00
-- url     : https://prove2.me/theorems/115bddb2-b4af-5a6a-8866-f8aa0b7a695c
-- title:
--   Ch10: det Phi eps both
-- statement:
--   The Ch10 construction uses the det Phi eps both property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_ShintaniSector.lean#L57-L60
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_ShintaniSector.lean#L57-L60

import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs
import Definitions.hex_11.hex_38.Def_QseriesFormalization_Ch10_EmbeddingSigns
import Mathlib.Data.ZMod.Basic
import Definitions.hex_ce.hex_0f.Def_QseriesFormalization_Ch10_ShintaniSector
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.detPhi_eps_both (u v : PhiInt) :
    detPhi (PhiInt.eps * u) (PhiInt.eps * v) = detPhi u v := by sorry
