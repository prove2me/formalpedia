-- Prove2me | solution 1 for QseriesFormalization.Ch10.star_mod2_is_frobenius
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:46:13.453187+00:00
-- url     : https://prove2.me/submissions/7ee8d296-651c-4816-ad27-9a267782097b

import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs
import Mathlib.Data.ZMod.Basic
import Definitions.hex_cc.hex_fa.Def_QseriesFormalization_Ch10_F4

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution (x : PhiInt) :
    toF4 (PhiInt.star x) =
      ((↑(x.a + x.b) : ZMod 2), (↑(-x.b) : ZMod 2)) := by
  rfl
end QseriesFormalization.Ch10
