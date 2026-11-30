-- Prove2me | Theorems.hex_03.hex_78.Thm_BramsonQueueing_Fluid_Aux_primitive_good_ae
-- name    : BramsonQueueing.Fluid.Aux.primitive_good_ae
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:41:29.353595+00:00
-- url     : https://prove2.me/theorems/0378af77-adca-43ac-9100-5f1155f7dbd6
-- title:
--   Strong-law event of the primitives has probability one
-- statement:
--   For the primitive data of an open multiclass queueing network — independent i.i.d. positive interarrival sequences $\xi_k$ (at external classes), i.i.d. positive service sequences $\gamma_k$, and i.i.d. routing decisions $\phi_k(i)$ with $P(\phi_k(0)=\ell)=P_{k\ell}$ — the strong-law event
--   $$G=\Big\{\tfrac1n\textstyle\sum_{i<n}\xi_k(i)\to 1/\alpha_k,\ \ \tfrac1n\sum_{i<n}\gamma_k(i)\to m_k,\ \ \tfrac1n\#\{i<n:\phi_k(i)=\ell\}\to P_{k\ell}\ \text{ for all } k,\ell\Big\}$$
--   has probability one.
--
--   This is the probability-one event (4.70) on which fluid limits are taken in Bramson, *Stability of Queueing Networks*, Section 4.3.
-- source:
--   Bramson, Stability of Queueing Networks, LNM 1950, Springer 2008, https://doi.org/10.1007/978-3-540-68896-9, Ch. 4, eq. (4.70), p. 111

import Definitions.hex_1c.hex_13.Def_BramsonQueueing_Fluid_Primitives

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace BramsonQueueing.Fluid

theorem Aux.primitive_good_ae {K J : ℕ} {d : NetworkData K J} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} (p : PrimitiveTriple d Ω μ) :
    ∀ᵐ ω ∂μ, PrimitiveGood p ω := by sorry

end BramsonQueueing.Fluid
