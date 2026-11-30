-- Prove2me | solution 1 for QseriesFormalization.Ch10.discreteLog_f4mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:47:52.4623+00:00
-- url     : https://prove2.me/submissions/6f38dd52-063c-442f-9b67-ae08237075fe

import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs
import Mathlib.Data.ZMod.Basic
import Definitions.hex_cc.hex_fa.Def_QseriesFormalization_Ch10_F4

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution (p q : ZMod 2 × ZMod 2)
    (hp : p ≠ (0, 0)) (hq : q ≠ (0, 0)) :
    discreteLog (f4mul p q) = discreteLog p + discreteLog q := by
  revert hp hq
  rcases p with ⟨a, b⟩; rcases q with ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide
end QseriesFormalization.Ch10
