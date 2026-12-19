-- Prove2me | Theorems.hex_01.hex_57.Thm_DerivativeChainPowerTransport_actual_power_energy_invariant
-- name    : DerivativeChainPowerTransport.actual_power_energy_invariant
-- status  : Proved
-- author  : @labuka
-- created : 2026-12-19T05:56:19.294359+00:00
-- url     : https://prove2.me/theorems/0157a611-40e2-5447-bd40-df275c050ec7
-- title:
--   The divisor energy is invariant under polynomial powers
-- statement:
--   **Notation.** For polynomials $P,Q$, let $S(P,Q)=\sum_{x}\sum_{y}|x-y|$ over the roots $x$ of $P$ and $y$ of $Q$, with multiplicity. Let $\hat p=p'/\deg p$ be the normalized derivative. Put $\mathcal E(p)=S(p,\hat p)-\tfrac12S(p,p)-\tfrac12S(\hat p,\hat p)$.
--
--   **Claim.** For every complex polynomial $p$ of degree at least $2$ and every $M\ge1$,
--   $$\mathcal E(p^M)=\mathcal E(p).$$
-- source:
--   Derivative-chain formalization, Lean module PowerDivisorInvariance (October 2026).

import Mathlib
import Definitions.hex_16.hex_fc.Def_DerivativeChainContinuation_PolynomialMoments
import Definitions.hex_5a.hex_30.Def_DerivativeChainGini_PairDropSignedEnergy
set_option autoImplicit false
namespace DerivativeChainContinuation
end DerivativeChainContinuation
namespace DerivativeChainDivisorAnchor
end DerivativeChainDivisorAnchor
namespace DerivativeChainPowerTransport
end DerivativeChainPowerTransport

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
open Polynomial DerivativeChainContinuation DerivativeChainDivisorAnchor
open DerivativeChainPowerTransport

theorem DerivativeChainPowerTransport.actual_power_energy_invariant (p : ℂ[X]) (hd : 2 ≤ p.natDegree)
    (M : ℕ) (hM : 1 ≤ M) :
    divisorEnergy (p^M) (monicDerivative (p^M))=divisorEnergy p (monicDerivative p) := by sorry
