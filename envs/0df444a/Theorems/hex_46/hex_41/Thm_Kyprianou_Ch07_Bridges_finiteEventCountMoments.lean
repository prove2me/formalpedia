-- Prove2me | Theorems.hex_46.hex_41.Thm_Kyprianou_Ch07_Bridges_finiteEventCountMoments
-- name    : Kyprianou.Ch07.Bridges.finiteEventCountMoments
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T23:17:01.263057+00:00
-- url     : https://prove2.me/theorems/4641d2e3-c2a3-5464-a1fc-dadd7028bf0f
-- title:
--   First and second moments of a finite event count
-- statement:
--   Express the count as a sum of indicator functions. Tonelli gives its first moment as the sum of probabilities, and expanding the square gives the sum of all ordered pair intersections.
-- source:
--   Erickson (1973), dependent Borel–Cantelli argument.

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Tactic
open MeasureTheory Filter Set
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.finiteEventCountMoments {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    (E : Nat → Set Omega) (hm : ∀ n, MeasurableSet (E n)) (I : Finset Nat) :
    let Z (w : Omega) := ∑ i ∈ I, (E i).indicator (fun _ => (1:ENNReal)) w
    Measurable Z ∧
    (∫⁻ w,Z w ∂P) = ∑ i ∈ I,P (E i) ∧
    (∫⁻ w,Z w^2 ∂P) = ∑ i ∈ I,∑ j ∈ I,P (E i ∩ E j) := by
  sorry
