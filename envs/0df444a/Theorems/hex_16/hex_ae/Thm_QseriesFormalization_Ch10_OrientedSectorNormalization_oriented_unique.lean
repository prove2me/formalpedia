-- Prove2me | Theorems.hex_16.hex_ae.Thm_QseriesFormalization_Ch10_OrientedSectorNormalization_oriented_unique
-- name    : QseriesFormalization.Ch10.OrientedSectorNormalization.oriented_unique
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:00:55.170617+00:00
-- url     : https://prove2.me/theorems/16ae16b9-5327-5309-8bbd-ad186d27638c
-- title:
--   Oriented Sector Normalization: oriented unique
-- statement:
--   The Oriented Sector Normalization construction uses the oriented unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_LNormalization.lean#L236-L266
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_LNormalization.lean#L236-L266

import Definitions.hex_1c.hex_2c.Def_QseriesFormalization_Ch10_SectorNormalization
import Definitions.hex_e5.hex_48.Def_QseriesFormalization_Ch10_SplitPrime
import Mathlib.Tactic
import Definitions.hex_9d.hex_cc.Def_QseriesFormalization_Ch10_LNormalization
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.OrientedSectorNormalization.oriented_unique
    {p : Nat} {x : PhiInt} {c : GeometricSectorCert x}
    (o₁ o₂ : OrientedSectorNormalization (p := p) x c) :
    o₁.oriented = o₂.oriented := by sorry
