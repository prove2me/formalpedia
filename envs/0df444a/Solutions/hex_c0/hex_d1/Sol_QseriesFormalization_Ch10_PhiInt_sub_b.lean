-- Prove2me | solution 1 for QseriesFormalization.Ch10.PhiInt.sub_b
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:57:03.792549+00:00
-- url     : https://prove2.me/submissions/f6fcc31a-a6a2-4ef2-b3f4-51a3c2d57435

import Mathlib.Tactic
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Ring.Int.Parity
import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
open QseriesFormalization.Ch10.PhiInt
namespace QseriesFormalization.Ch10.PhiInt
theorem _root_.solution (x y : PhiInt) : (x - y).b = x.b - y.b := rfl
end QseriesFormalization.Ch10.PhiInt
