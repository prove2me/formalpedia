-- Prove2me | solution 1 for QseriesFormalization.Ch10.PhiInt.neg_a
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:56:57.438855+00:00
-- url     : https://prove2.me/submissions/5a63c1dc-31ce-459b-bb01-2887e50db94d

import Mathlib.Tactic
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Ring.Int.Parity
import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
open QseriesFormalization.Ch10.PhiInt
namespace QseriesFormalization.Ch10.PhiInt
theorem _root_.solution (x : PhiInt) : (-x).a = -x.a := rfl
end QseriesFormalization.Ch10.PhiInt
