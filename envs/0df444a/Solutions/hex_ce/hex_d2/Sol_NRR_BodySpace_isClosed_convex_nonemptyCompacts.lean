-- Prove2me | solution 1 for NRR.BodySpace.isClosed_convex_nonemptyCompacts
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:12:27.332298+00:00
-- url     : https://prove2.me/submissions/1a14bcbb-1853-4388-8cb1-dfbfb008659f

import Mathlib
import Definitions.hex_cb.hex_79.Def_NRR_BodySpace_Topology
import Definitions.hex_40.hex_81.Def_NRR_BodySpace_ConvexClosed
import Theorems.hex_a6.hex_f1.Thm_NRR_BodySpace_convex_limit_of_tendsto
import Theorems.hex_aa.hex_b6.Thm_NRR_Geometry_ConvexBody_isClosed


set_option autoImplicit true
open MeasureTheory Metric Filter Topology EMetric
open NRR.Geometry
open NRR
open NRR.BodySpace
variable {C : ℕ → TopologicalSpace.NonemptyCompacts Plane}
variable {C₀ : TopologicalSpace.NonemptyCompacts Plane}
namespace NRR.BodySpace
theorem _root_.solution :
    IsClosed {
      C : TopologicalSpace.NonemptyCompacts Plane |
        Convex ℝ (C : Set Plane)
    } := by
  apply IsSeqClosed.isClosed
  intro C C₀ hmem hC
  exact convex_limit_of_tendsto hC hmem
end NRR.BodySpace
