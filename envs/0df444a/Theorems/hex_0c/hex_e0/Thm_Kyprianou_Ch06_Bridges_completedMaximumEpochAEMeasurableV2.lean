-- Prove2me | Theorems.hex_0c.hex_e0.Thm_Kyprianou_Ch06_Bridges_completedMaximumEpochAEMeasurableV2
-- name    : Kyprianou.Ch06.Bridges.completedMaximumEpochAEMeasurableV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T10:35:47.423538+00:00
-- url     : https://prove2.me/theorems/0ce09763-eaaf-5bd7-bd30-f91705848b50
-- title:
--   Almost-sure measurability of the last completed maximum epoch
-- statement:
--   For a right-continuous path with measurable coordinates, measurable horizon, measurable endpoint and measurable maximum value, the last completed maximum epoch is almost-surely measurable.
-- source:
--   Kyprianou (2006), Theorem 6.16(i)

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory Filter Set
open scoped NNReal Topology
set_option autoImplicit false

/-- Completed maximum epochs are almost surely measurable by the
countable threshold formula, including a maximum only at a left limit. -/
theorem Kyprianou.Ch06.Bridges.completedMaximumEpochAEMeasurableV2 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (X : NNReal → Omega → Real)
    (e : Omega → NNReal) (high : Omega → Real)
    (he : Measurable e) (hX : ∀ t, Measurable (X t))
    (hh : AEMeasurable high P)
    (hend : AEMeasurable (fun w => X (e w) w) P)
    (hRC : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t)
    (hne : ∀ᵐ w ∂P, ∀ eps : Real, 0 < eps →
      ∃ u : NNReal, u ≤ e w ∧ high w - eps < X u w) :
    AEMeasurable (fun w => sSup {r : NNReal | r ≤ e w ∧
      ∀ eps : Real, 0 < eps → ∃ u : NNReal, u ≤ e w ∧
        |(u : Real) - (r : Real)| < eps ∧ high w - eps < X u w}) P := by
  sorry
