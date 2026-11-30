-- Prove2me | solution 1 for QseriesFormalization.Ch10.discreteLog_star_eq_double
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:47:40.840143+00:00
-- url     : https://prove2.me/submissions/8c248672-835c-437c-8166-77d740d3da56

import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs
import Mathlib.Data.ZMod.Basic
import Definitions.hex_cc.hex_fa.Def_QseriesFormalization_Ch10_F4

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution :
    ∀ p : ZMod 2 × ZMod 2, p ≠ (0, 0) →
    discreteLog (p.1 + p.2, p.2) = 2 * discreteLog p := by
  rintro ⟨a, b⟩ _
  fin_cases a <;> fin_cases b <;> decide
end QseriesFormalization.Ch10
