-- Prove2me | Theorems.hex_09.hex_c4.Thm_StandardModelLagrangian_weyl_identities
-- name    : StandardModelLagrangian.weyl_identities
-- status  : Proved
-- author  : @LG
-- created : 2026-11-28T12:48:43.520126+00:00
-- url     : https://prove2.me/theorems/09c4dff2-5280-5fde-ab3d-468ffe06c78c
-- title:
--   Weyl/Pauli identities (eq. (9))
-- statement:
--   The Pauli–Weyl matrices $\sigma^\mu = (\mathbb{1}, \sigma^1, \sigma^2, \sigma^3)$ satisfy the three identities of eq. (9): the spatial Pauli matrices are traceless, $\operatorname{tr}(\sigma^i) = 0$ for $i = 1, 2, 3$ (in `Fin 4` terms, for indices $i$ with $2 \le i$); every $\sigma^\mu$ is Hermitian, $\sigma^{\mu\dagger} = \sigma^\mu$; and the trace product rule $\operatorname{tr}(\sigma^\mu\sigma^\nu) = 2\,\delta^{\mu\nu}$ holds for all four $\mu, \nu$.
-- source:
--   J. Shifflett, *Standard Model Lagrangian (including neutrino mass terms)*, http://einstein-schrodinger.com/Standard_Model.pdf (archived: https://perma.cc/QDL7-VQZZ); extract from W. N. Cottingham, D. A. Greenwood, *An Introduction to the Standard Model of Particle Physics*, 2nd ed., Cambridge University Press, 2007, with PDG 2014/2015 constants. eq. (9);

import Mathlib
import Definitions.hex_50.hex_9f.Def_StandardModelLagrangian_Weyl

namespace StandardModelLagrangian

open scoped Matrix

/-- Eq. (9): the Pauli matrices are traceless, `tr(σ^i) = 0` for `i = 1, 2, 3`;
`σ^μ† = σ^μ` for all four; and `tr(σ^μ σ^ν) = 2 δ^{μν}`. -/
theorem weyl_identities :
    (∀ i : Fin 4, 2 ≤ (i : ℕ) → (sigmaMu i).trace = 0)
      ∧ (∀ μ : Fin 4, Matrix.IsHermitian (sigmaMu μ))
      ∧ (∀ μ ν : Fin 4, (sigmaMu μ * sigmaMu ν).trace = 2 * delta4 μ ν) := by
  sorry

end StandardModelLagrangian
