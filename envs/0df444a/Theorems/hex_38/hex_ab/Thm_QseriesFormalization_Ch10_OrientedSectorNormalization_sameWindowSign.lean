-- Prove2me | Theorems.hex_38.hex_ab.Thm_QseriesFormalization_Ch10_OrientedSectorNormalization_sameWindowSign
-- name    : QseriesFormalization.Ch10.OrientedSectorNormalization.sameWindowSign
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T20:58:15.091805+00:00
-- url     : https://prove2.me/theorems/38ab328b-5a17-53cc-91a4-881b7920aff6
-- title:
--   Oriented Sector Normalization: same Window Sign
-- statement:
--   The Oriented Sector Normalization construction uses the same Window Sign property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_LNormalization.lean#L288-L295
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_LNormalization.lean#L288-L295

import Definitions.hex_1c.hex_2c.Def_QseriesFormalization_Ch10_SectorNormalization
import Definitions.hex_e5.hex_48.Def_QseriesFormalization_Ch10_SplitPrime
import Mathlib.Tactic
import Definitions.hex_9d.hex_cc.Def_QseriesFormalization_Ch10_LNormalization
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.OrientedSectorNormalization.sameWindowSign
    {p : Nat} {x : PhiInt} {c : GeometricSectorCert x}
    (o : OrientedSectorNormalization (p := p) x c) :
    SameWindowSign o.oriented := by sorry
