-- Prove2me | Theorems.hex_41.hex_30.Thm_BramsonQueueing_FIFOKelly_Renewal_network_moment
-- name    : BramsonQueueing.FIFOKelly.Renewal.network_moment
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T23:47:43.852855+00:00
-- url     : https://prove2.me/theorems/4130c0de-16f6-4d44-b13a-8badf1b7bb54
-- title:
--   Linear growth of the expected state size
-- statement:
--   For every HL queueing network whose sample paths satisfy the pathwise queueing network equations on the good set, the size of the state grows at most linearly in expectation: there is $b\ge0$ such that for every initial state $x$ and time $t\ge0$,
--   $$\mathbb E_x|X(t)|\le |x|+b\,(t+1).$$
--
--   This is the linear growth bound behind (4.89), (4.92) and (4.98) of Propositions 4.14–4.15.
-- source:
--   Bramson, Stability of Queueing Networks, LNM 1950 (2008), §4.4, (4.89), (4.92), (4.98), printed pp. 118-122 (PDF 126-130)

import Definitions.hex_72.hex_d7.Def_BramsonQueueing_FIFOKelly_QNEq

namespace BramsonQueueing.FIFOKelly

open MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal

theorem Renewal.network_moment {K J : ℕ} {S Ω : Type} [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] [LocallyCompactSpace S]
    [TopologicalSpace.SeparableSpace S] [MeasurableSpace Ω] (N : HLNetwork K J S Ω)
    (hQ : ∀ ω, GoodPrimitives N.parameters N.primitives ω → ∀ x : S, QNEquations N x ω) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ (x : S) (t : ℝ≥0),
      ∫⁻ y, ENNReal.ofReal (nsize N y) ∂(N.process.transition t x) ≤
        ENNReal.ofReal (nsize N x + b * ((t : ℝ) + 1)) := by sorry

end BramsonQueueing.FIFOKelly
