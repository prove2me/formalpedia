-- Prove2me | solution 1 for QseriesFormalization.Ch10.PhiInt.one_b
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:51:21.017042+00:00
-- url     : https://prove2.me/submissions/c5d7c856-a81c-4dc0-b043-7db44dad10b6

import Mathlib.Tactic
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Ring.Int.Parity
import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
open QseriesFormalization.Ch10.PhiInt
namespace QseriesFormalization.Ch10.PhiInt
theorem _root_.solution : (1 : PhiInt).b = 0 := rfl
end QseriesFormalization.Ch10.PhiInt
