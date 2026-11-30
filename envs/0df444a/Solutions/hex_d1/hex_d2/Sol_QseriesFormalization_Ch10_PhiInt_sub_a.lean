-- Prove2me | solution 1 for QseriesFormalization.Ch10.PhiInt.sub_a
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:57:00.908865+00:00
-- url     : https://prove2.me/submissions/55582d1d-c238-4d07-a33f-c263487e408d

import Mathlib.Tactic
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Ring.Int.Parity
import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
open QseriesFormalization.Ch10.PhiInt
namespace QseriesFormalization.Ch10.PhiInt
theorem _root_.solution (x y : PhiInt) : (x - y).a = x.a - y.a := rfl
end QseriesFormalization.Ch10.PhiInt
