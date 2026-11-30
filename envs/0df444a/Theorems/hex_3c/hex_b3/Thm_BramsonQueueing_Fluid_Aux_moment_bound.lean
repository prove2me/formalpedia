-- Prove2me | Theorems.hex_3c.hex_b3.Thm_BramsonQueueing_Fluid_Aux_moment_bound
-- name    : BramsonQueueing.Fluid.Aux.moment_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:41:49.43369+00:00
-- url     : https://prove2.me/theorems/3cb35376-55ba-42a0-b8e9-8dd4f1cb377b
-- title:
--   Linear growth of the expected state size
-- statement:
--   For every HL queueing network there is a constant $b\ge0$ such that, for every initial state $x$ and every time $t\ge0$,
--   $$\mathbb E_x|X(t)|\le |x|+b\,(t+1),$$
--   where $|x|=|z|+|u|+|v|$ is the size of a state (number of jobs plus total residual interarrival and service times).
--
--   This linear moment bound is the time-uniform form of (4.89) and (4.92) of Bramson's *Stability of Queueing Networks* used in (4.98) of the proof of Theorem 4.16.
-- source:
--   Bramson, Stability of Queueing Networks, LNM 1950, Springer 2008, https://doi.org/10.1007/978-3-540-68896-9, Ch. 4, eqs. (4.89), (4.92), (4.98), pp. 118-122

import Definitions.hex_c6.hex_55.Def_BramsonQueueing_Fluid_FluidLimits

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace BramsonQueueing.Fluid

theorem Aux.moment_bound {K J : ℕ} {d : NetworkData K J} {S Ω : Type*}
    [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    [LocallyCompactSpace S] [SecondCountableTopology S] [MeasurableSpace Ω]
    (n : HLNetwork d S Ω) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ x (t : ℝ≥0),
      ∫⁻ y, ENNReal.ofReal (n.size y) ∂(n.process.transition t x) ≤
        ENNReal.ofReal (n.size x + b * ((t : ℝ) + 1)) := by sorry

end BramsonQueueing.Fluid
