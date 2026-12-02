-- Prove2me | Theorems.hex_2d.hex_38.Thm_PowerOfDUniversality_Fluid_fluid_measurable_jsqd
-- name    : PowerOfDUniversality.Fluid.fluid_measurable_jsqd
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:35:02.138792+00:00
-- url     : https://prove2.me/theorems/2d38dc4a-22c8-59d2-8135-65403c00cdaf
-- title:
--   Measurability of the fluid-scaled JSQ$(d)$ sample paths
-- statement:
--   Let a system with $N$ servers, buffer $b$ and arrival rate $\lambda$ be built from its uniformized clock and marks and its initial occupancy vector. Fix $d$ and let it run under JSQ$(d)$.
--
--   Then the map
--
--   $$
--   \omega\ \longmapsto\ \big(q(\omega,t)_i\big)_{t\in[0,\infty),\ i\in\mathbb N},\qquad q(\omega,t)_i=\frac{Q_i(\omega,t)}{N},
--   $$
--
--   from the sample space into the path space $([0,\infty)\to\mathbb R^{\mathbb N})$ is measurable for the product $\sigma$-algebra. In other words, every coordinate $\omega\mapsto Q_i(\omega,t)/N$ is a random variable.
--
--   This is the measurability needed to speak of the law of the fluid-scaled process $q^{d(N)}(\cdot)$ in Theorem 2.1.
-- source:
--   Mukherjee, Borst, van Leeuwaarden, Whiting, Universality of Power-of-d Load Balancing in Many-Server Systems, arXiv:1612.00723v2, §2.1 (p. 4) and the uniformized construction of §3 (pp. 10–15); measurability of $q^{d(N)}(\cdot)$ as a random element, implicit in Theorem 2.1

import Mathlib
import Definitions.hex_57.hex_23.Def_PowerOfDUniversality_Fluid_Model
import Definitions.hex_93.hex_bb.Def_PowerOfDUniversality_Fluid_FluidSpace

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace PowerOfDUniversality.Fluid

theorem fluid_measurable_jsqd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ} {b : ℕ∞}
    {lam : ℝ} (sys : System P N b lam) (d : ℕ) :
    Measurable (fun ω (t : ℝ≥0) => sys.fluid (jsqd N d) ω t) := by sorry

end PowerOfDUniversality.Fluid
