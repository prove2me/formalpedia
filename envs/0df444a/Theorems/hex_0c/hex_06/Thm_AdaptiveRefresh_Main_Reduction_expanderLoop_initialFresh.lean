-- Prove2me | Theorems.hex_0c.hex_06.Thm_AdaptiveRefresh_Main_Reduction_expanderLoop_initialFresh
-- name    : AdaptiveRefresh.Main.Reduction.expanderLoop_initialFresh
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-13T00:33:49.353219+00:00
-- url     : https://prove2.me/theorems/0c061d4b-9224-5019-872e-95f39d2b7b93
-- title:
--   Initialize the first private child of the expander coordinator
-- statement:
--   The boot passage reads the input and capacity, configures the scheduler, and enters the fresh exact or sampled child with the advertised input and protected tape.
-- source:
--   https://arxiv.org/pdf/2612.15095#page=7

import Definitions.hex_8f.hex_da.Def_AdaptiveRefresh_Main_ExpanderLoopState
set_option autoImplicit false

open MeasureTheory Filter VehicleRoutingSurvey.Routing
open scoped ENNReal BigOperators Topology

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

theorem AdaptiveRefresh.Main.Reduction.expanderLoop_initialFresh (x : ExpanderLoopInput) (tapes : x.Tapes)
    (hEta : x.eta = phaseAccuracy x.D x.q (2 + ((max 2 x.m).log2 : ℝ)) x.eps)
    (hValid : ValidGraph x.n x.graph) (hUnit : UnweightedInput x.graph)
    (hCapacity : x.graph.length ≤ x.m) :
    ∃ tick p, ExpanderLoopFresh x tapes tick p ∧ p.birth = x.graph ∧
      (x.run tapes tick).1.outputs = [] ∧ p.slot.val = 1 ∧
      (x.run tapes tick).1.work = 10 + (64 + 8 * x.bits + 26 * x.graph.length +
        (16 + ((expanderAccuracyForBootCode x.D x.q).length + (5 * x.bits + 10)))) + 11 ∧
      (p.prior = ([], []) ∧ p.sampled = decide (x.n < p.birth.length)) ∧
      ExpanderBootHeader tapes tick := by sorry
