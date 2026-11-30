-- Prove2me | Theorems.hex_06.hex_64.Thm_BramsonQueueing_Fluid_Aux_subcritical_of_fluid_limits_stable
-- name    : BramsonQueueing.Fluid.Aux.subcritical_of_fluid_limits_stable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:41:45.472965+00:00
-- url     : https://prove2.me/theorems/0664d438-46d6-4ebe-81c4-1ae5d84a2978
-- title:
--   Stable fluid limits imply subcriticality
-- statement:
--   If the family of fluid limits of an HL queueing network is stable (there is $N>0$ with $\bar Z(t)=0$ for $t\ge N|\bar Z(0)|$ for every fluid limit), then the network is subcritical: every station $j$ has traffic intensity
--   $$\rho_j=\sum_{k\in C(j)} m_k\lambda_k<1,\qquad \lambda=(I-P^{\mathsf T})^{-1}\alpha .$$
--
--   This is the second corollary to Proposition 4.12 of Bramson's *Stability of Queueing Networks*, invoked in the proof of Proposition 4.15.
-- source:
--   Bramson, Stability of Queueing Networks, LNM 1950, Springer 2008, https://doi.org/10.1007/978-3-540-68896-9, Ch. 4, Corollary 2 to Prop. 4.12 (p. 115), used in proof of Prop. 4.15 (p. 119)

import Definitions.hex_c6.hex_55.Def_BramsonQueueing_Fluid_FluidLimits

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace BramsonQueueing.Fluid

theorem Aux.subcritical_of_fluid_limits_stable {K J : ℕ} {d : NetworkData K J} {S Ω : Type*}
    [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    [LocallyCompactSpace S] [SecondCountableTopology S] [MeasurableSpace Ω]
    (n : HLNetwork d S Ω)
    (h : FluidLimitsStable n) : Subcritical d := by sorry

end BramsonQueueing.Fluid
