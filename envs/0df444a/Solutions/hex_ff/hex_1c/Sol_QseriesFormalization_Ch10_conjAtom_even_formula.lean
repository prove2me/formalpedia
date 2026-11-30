-- Prove2me | solution 1 for QseriesFormalization.Ch10.conjAtom_even_formula
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:58:37.447119+00:00
-- url     : https://prove2.me/submissions/44d9fb50-882d-42f6-988f-33965e3ddb89

import Definitions.hex_b1.hex_e0.Def_QseriesFormalization_Ch10_OneAtom
import Definitions.hex_cc.hex_fa.Def_QseriesFormalization_Ch10_F4
import Definitions.hex_fd.hex_19.Def_QseriesFormalization_Ch10_SignCoherence

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution (k t : Int) :
    conjAtom (k, 2 * t) = (t, 2 * k) := by
  apply Prod.ext
  · change (2 * t) / 2 = t
    exact Int.mul_ediv_cancel_left t (by norm_num)
  · rfl
end QseriesFormalization.Ch10
