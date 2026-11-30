-- Prove2me | Theorems.hex_44.hex_3a.Thm_Kyprianou_Ch06_closedRegularStoppedRationalGerm
-- name    : Kyprianou.Ch06.closedRegularStoppedRationalGerm
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T19:39:58.517843+00:00
-- url     : https://prove2.me/theorems/443aa70e-8c9f-4adb-a56f-efe64d3cc131
-- title:
--   Closed regularity gives a nonnegative right germ after all rational strict passages
-- statement:
--   Almost surely, after each finite strict upper passage of a rational level the increment process takes nonnegative values at arbitrarily small positive rational times. Uses the measurable germ and stopped-state fresh path product law, transported from the completed space.
-- source:
--   Kyprianou (2006), Chapter 6 inverse local time, strong Markov property.

import Theorems.hex_e6.hex_86.Thm_Kyprianou_Ch06_closedRegularRationalNonnegativeGerm
import Theorems.hex_e2.hex_ee.Thm_Kyprianou_Ch06_strictPassageStoppedStateInterface
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.Tactic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem closedRegularStoppedRationalGerm {Omega : Type} [mOmega : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (hX : IsRealLevyProcess P X)
    (hreg : IsRegularFor P X 0 (Ici 0)) :
    ∀ᵐ w ∂P, ∀ x : ℚ,
      let tau := firstEntranceTime X 0 (Ioi (x:ℝ)) w
      tau ≠ ⊤ → ∀ d : ℚ, 0 < d → ∃ q : ℚ, 0 < q ∧ q < d ∧
        X (tau.untopD 0 + Real.toNNReal (q:ℝ)) w ≥ X (tau.untopD 0) w := by
  sorry
end Kyprianou.Ch06
