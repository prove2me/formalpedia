-- Prove2me | Theorems.hex_27.hex_e6.Thm_ReputationExit_signal_cdf_regular
-- name    : ReputationExit.signal_cdf_regular
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T12:38:30.297316+00:00
-- url     : https://prove2.me/theorems/27e6c68d-a535-51f3-b747-b4aafa2fc238
-- title:
--   The signal distribution $F_x(x\mid\theta)$ is decreasing in the state with positive density
-- statement:
--   This records the regularity of the signal distribution noted after Assumption 3 (Section 5.1, p. 20). There, Assumption 3 "also guarantees $F_x$ admits a strictly positive density and that $F_x(x\mid\theta)$ is decreasing in the realized state."
--
--   Signals are $x_i = \theta + \varsigma\varepsilon_i$ with noise level $\varsigma > 0$, where the noise $\varepsilon_i$ has a continuous, strictly positive, integrable density $q$. Let $Q$ be the cumulative distribution function of the noise. The probability that a dissident's signal falls below $x$ in state $\theta$ is
--   $$F_x(x\mid\theta) = Q\!\left(\frac{x-\theta}{\varsigma}\right).$$
--   This is also the mass of attackers in state $\theta$ when everybody attacks exactly at signals below $x$. For all $x$ and $\theta$:
--
--   1. $\theta \mapsto F_x(x\mid\theta)$ is strictly decreasing;
--   2. $x \mapsto F_x(x\mid\theta)$ is strictly increasing;
--   3. $x \mapsto F_x(x\mid\theta)$ is differentiable, with strictly positive density
--   $$\frac{\partial}{\partial x}F_x(x\mid\theta) = \frac{1}{\varsigma}\,q\!\left(\frac{x-\theta}{\varsigma}\right).$$
--
--   Property 1 is the monotonicity that makes the aggregate attack against a cutoff strategy decreasing in the regime's strength, which underlies the critical state $\theta^*$. Property 3 is the first-order approach used in Proposition 5.
--
--   **Formalization Note** $F_x(x\mid\theta)$ is expressed as the attack mass `G.attackMass ς (RegimeGame.cutoff x).1 θ` of the cutoff profile at $x$.
-- source:
--   Reputation in the Shadow of Exit (mission resource paper), Section 5.1, p. 20, remark after Assumption 3 ("Assumption 3 also guarantees F_x admits a strictly positive density and that F_x(x|theta) is decreasing in the realized state")

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime

set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

theorem signal_cdf_regular (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hqc : Continuous G.q)
    (hqpos : ∀ x, 0 < G.q x) (hqi : Integrable G.q) (x θ : ℝ) :
    StrictAnti (fun t => G.attackMass ς (RegimeGame.cutoff x).1 t) ∧
      StrictMono (fun k => G.attackMass ς (RegimeGame.cutoff k).1 θ) ∧
      HasDerivAt (fun k => G.attackMass ς (RegimeGame.cutoff k).1 θ)
        (G.q ((x - θ) / ς) / ς) x := by sorry
