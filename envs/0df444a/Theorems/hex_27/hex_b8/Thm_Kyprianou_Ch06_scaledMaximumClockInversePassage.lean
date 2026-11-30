-- Prove2me | Theorems.hex_27.hex_b8.Thm_Kyprianou_Ch06_scaledMaximumClockInversePassage
-- name    : Kyprianou.Ch06.scaledMaximumClockInversePassage
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T13:04:00.55448+00:00
-- url     : https://prove2.me/theorems/27b852f6-8f68-59a5-b87e-d4d2a5ea1857
-- title:
--   Inverse of a scaled maximum clock equals strict upward first passage
-- statement:
--   For a path starting at zero and bounded above on compact intervals, the inverse of a positive deterministic multiple of its running maximum is strict first passage of the original path above the correspondingly scaled level.
-- source:
--   Kyprianou (2006), Exercise 6.6; inverse maximum clock and strict passage.

import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Mathlib.Tactic.Linarith
open Set MeasureTheory Filter
open scoped NNReal ENNReal
open Kyprianou.Ch06
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem scaledMaximumClockInversePassage {Omega : Type} (X : NNReal → Omega → ℝ)
    (L : NNReal → Omega → NNReal) (w : Omega)
    (c : ℝ) (hc : 0 < c)
    (h0 : X 0 w = 0)
    (hb : ∀ t, BddAbove ((fun u => X u w) '' Icc 0 t))
    (hL : ∀ t, (L t w : ℝ) = c * runningMaximum X t w)
    (s : NNReal) :
    inverseLocalTime L s w = firstEntranceTime X 0 (Ioi ((s:ℝ)/c)) w := by
  sorry
end Kyprianou.Ch06
