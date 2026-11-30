-- Prove2me | Theorems.hex_00.hex_d4.Thm_QseriesFormalization_Ch10_splitPrimeCert_at_least_one_contributes
-- name    : QseriesFormalization.Ch10.splitPrimeCert_at_least_one_contributes
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T20:10:54.453604+00:00
-- url     : https://prove2.me/theorems/00d4ddbb-9fbb-5585-b5c5-4ec7532999b8
-- title:
--   Ch10: split Prime Cert at least one contributes
-- statement:
--   The Ch10 construction uses the split Prime Cert at least one contributes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_SplitPrime.lean#L79-L83
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_SplitPrime.lean#L79-L83

import Definitions.hex_b8.hex_0e.Def_QseriesFormalization_Ch10_BadClass
import Mathlib.Data.ZMod.Basic
import Definitions.hex_e5.hex_48.Def_QseriesFormalization_Ch10_SplitPrime
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.splitPrimeCert_at_least_one_contributes
    {p : Nat} (sp : SplitPrimeCert p) (c : SectorCert sp.π) :
    Contributes sp.π c ∨
      Contributes (PhiInt.star sp.π) (reflectedSectorCert sp.π c) := by sorry
