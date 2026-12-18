-- Prove2me | Theorems.hex_3a.hex_52.Thm_InfoPotentialQIC_lemma_A_4
-- name    : InfoPotentialQIC.lemma_A_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:20:49.762708+00:00
-- url     : https://prove2.me/theorems/3a52bbd3-8d84-57fc-9016-5061a34363c9
-- title:
--   Lemma A.4 — replacing the second block by a pure state
-- statement:
--   Let $0\le z\le1/2$, $|\omega|\le1$, $t=|\omega|^2$, $h=1-(1-t)z^2$, $\tilde\rho_{TQ}(\omega,z)$ the normalized state with pure conditional blocks and $d_\omega(z)=\det\operatorname{Tr}_T\tilde\rho_{TQ}(\omega,z)$. For every $u\in[1,2]$,
--   $$\big|F_u(\hat\rho_{TQ}(1,\omega,z),\sigma_{TQ}(1,\omega,z))-\varphi_u(d_\omega(z))\big|\le200z^2 .$$
--
--   Differences from the source: none.
-- source:
--   Yao and Zhou, Information Potential: A Variational Approach to Quantum Information Complexity, arXiv:2609.39328v2, Lemma A.4, p. 29

import Mathlib
import Definitions.hex_3f.hex_8e.Def_InfoPotentialQIC_Reduced

open Matrix ComplexConjugate
open scoped ComplexOrder Kronecker

namespace InfoPotentialQIC

/-- Yao and Zhou, arXiv:2609.39328v2, Lemma A.4, p. 29. Let `0 ≤ z ≤ 1/2`, `|ω| ≤ 1`, `t = |ω|²`,
`h = 1 − (1 − t) z²`, `ρ̃_TQ(ω, z)` the normalized state with pure conditional blocks,
`ρ̃_Q = Tr_T ρ̃_TQ(ω, z)` and `d_ω(z) = det ρ̃_Q`. For every `u ∈ [1, 2]`,
`|F_u(ρ̂_TQ(1, ω, z), σ_TQ(1, ω, z)) − φ_u(d_ω(z))| ≤ 200 z²`. -/
theorem lemma_A_4 (u z : ℝ) (ω : ℂ) (hu : u ∈ Set.Icc (1 : ℝ) 2) (hz : z ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hω : ‖ω‖ ≤ 1) :
    |Fu u (rhoHat 1 ω z) (sigmaTQ 1 ω z) - phiU u (dOmega ω z)| ≤ 200 * z ^ 2 := by sorry

end InfoPotentialQIC
