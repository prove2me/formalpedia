-- Prove2me | solution 1 for QseriesFormalization.Ch10.PhiInt.neg_b
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:57:00.358793+00:00
-- url     : https://prove2.me/submissions/13878e33-d19a-4d8f-9aa7-a5227f53abb9

import Mathlib.Tactic
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Ring.Int.Parity
import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
open QseriesFormalization.Ch10.PhiInt
namespace QseriesFormalization.Ch10.PhiInt
theorem _root_.solution (x : PhiInt) : (-x).b = -x.b := rfl
end QseriesFormalization.Ch10.PhiInt
