-- Prove2me | Theorems.hex_24.hex_cc.Thm_QseriesFormalization_Ch10_iotaCert_eps_invariant
-- name    : QseriesFormalization.Ch10.iotaCert_eps_invariant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:58:26.571129+00:00
-- url     : https://prove2.me/theorems/24cc188c-f844-5a06-9a50-d1de4d0c00a4
-- title:
--   Ch10: iota Cert eps invariant
-- statement:
--   The Ch10 construction uses the iota Cert eps invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_IotaInvariant.lean#L42-L48
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_IotaInvariant.lean#L42-L48

import Definitions.hex_ce.hex_0f.Def_QseriesFormalization_Ch10_ShintaniSector
import Definitions.hex_cc.hex_fa.Def_QseriesFormalization_Ch10_F4
import Definitions.hex_79.hex_8a.Def_QseriesFormalization_Ch10_IotaInvariant
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.iotaCert_eps_invariant
    (x : PhiInt) (c : SectorCert x) (cε : SectorCert (PhiInt.eps * x))
    (hδ : cε.δ = c.δ + 1) (hx : toF4 x ≠ (0, 0)) :
    iotaCert (PhiInt.eps * x) cε = iotaCert x c := by sorry
