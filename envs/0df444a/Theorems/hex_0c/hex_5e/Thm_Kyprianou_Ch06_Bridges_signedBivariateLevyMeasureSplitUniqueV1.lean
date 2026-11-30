-- Prove2me | Theorems.hex_0c.hex_5e.Thm_Kyprianou_Ch06_Bridges_signedBivariateLevyMeasureSplitUniqueV1
-- name    : Kyprianou.Ch06.Bridges.signedBivariateLevyMeasureSplitUniqueV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T23:04:47.720842+00:00
-- url     : https://prove2.me/theorems/0c5e2bb2-d128-57ee-ada1-1ea279e99ccb
-- title:
--   Uniqueness of signed bivariate Lévy measure allocation off the spatial zero axis
-- statement:
--   Restriction of the total measure to the positive spatial half-plane identifies the positive component, since both negative components vanish there and each positive component vanishes on its complement. Restriction to the complementary half-plane identifies the negative component. No cancellation of infinite measure masses is required. The lemma isolates the signed measure allocation step in the admissible Wiener–Hopf factor uniqueness proof.
-- source:
--   Kyprianou (2006), Corollary 6.19, p.167

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Uniqueness of the positive and negative spatial parts of a bivariate
Lévy measure when neither decomposition has mass on the zero spatial axis. -/
theorem Kyprianou.Ch06.Bridges.signedBivariateLevyMeasureSplitUniqueV1
    (mp mm np nm : Measure (NNReal × Real))
    (hp : mp {z | z.2 ≤ 0} = 0) (hm : mm {z | 0 ≤ z.2} = 0)
    (hp' : np {z | z.2 ≤ 0} = 0) (hm' : nm {z | 0 ≤ z.2} = 0)
    (h : mp + mm = np + nm) : mp = np ∧ mm = nm := by
  sorry
