-- Prove2me | Theorems.hex_3c.hex_ae.Thm_Kyprianou_Ch06_Bridges_finiteMarkedClockAttainsCeilingV2
-- name    : Kyprianou.Ch06.Bridges.finiteMarkedClockAttainsCeilingV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T11:40:00.234237+00:00
-- url     : https://prove2.me/theorems/3cae1735-a341-5498-8a96-528f60dd52b0
-- title:
--   Finite marked maximum clock attains its ceiling
-- statement:
--   If the nonnegative mark partial sums are unbounded, finite total local time forces bounded contact counts. The largest realised integer count gives a time attaining the clock ceiling.
-- source:
--   Kyprianou (2006), Theorem 6.15

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Mathlib.Algebra.Order.BigOperators.Group.Finset
open MeasureTheory Filter Set
open scoped NNReal ENNReal BigOperators
open Kyprianou.Ch06
set_option autoImplicit false

/-- A finite clock whose discrete contact count is marked by divergent
nonnegative partial sums must attain its ceiling. -/
theorem Kyprianou.Ch06.Bridges.finiteMarkedClockAttainsCeilingV2 {Omega : Type} (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal) (marks : Nat → Omega → NNReal)
    (w : Omega)
    (hcount : ∀ t : NNReal, ∃ h : Set.Finite
      {u : NNReal | 0 < u ∧ u ≤ t ∧ X u w = runningMaximum X u w},
      L t w = ∑ i ∈ Finset.range (h.toFinset.card + 1), marks i w)
    (hdiv : ∀ b : NNReal, ∃ n : Nat,
      b < ∑ i ∈ Finset.range n, marks i w)
    (hfin : totalLocalTimeV2 L w ≠ ⊤) :
    ∃ T : NNReal, ∀ t, L t w ≤ L T w := by
  sorry
