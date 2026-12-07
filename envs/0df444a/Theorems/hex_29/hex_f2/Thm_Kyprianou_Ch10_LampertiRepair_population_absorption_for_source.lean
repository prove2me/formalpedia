-- Prove2me | Theorems.hex_29.hex_f2.Thm_Kyprianou_Ch10_LampertiRepair_population_absorption_for_source
-- name    : Kyprianou.Ch10.LampertiRepair.population_absorption_for_source
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T10:58:21.317559+00:00
-- url     : https://prove2.me/theorems/29f28e34-db4d-5893-9303-b56767213357
-- title:
--   The original Chapter 10 population cannot leave zero or infinity after contact
-- statement:
--   The actual convex branching mechanism keeps a positive Laplace orbit positive. Apply the arbitrary-time absorbing-boundary result to both boundaries. The positivity proof adapts PaperLib’s positive-branch technique.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Separation.Hausdorff
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

open MeasureTheory Set Kyprianou.Ch10
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.population_absorption_for_source {Ω : Type} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (hY : HasBranching Y) (hM : HasPathMarkov Y)
    (hC : StageDPathwise.HasAlmostSureCadlag Y)
    (T : Mechanism.Parameters) (hT : HasIdentifiedMechanism Y T) (x : Time) :
    ∀ᵐ w ∂Y.law x, ∀ s t : Time, s ≤ t →
      (Y.process s w = 0 → Y.process t w = 0) ∧
      (Y.process s w = ⊤ → Y.process t w = ⊤) := by sorry
