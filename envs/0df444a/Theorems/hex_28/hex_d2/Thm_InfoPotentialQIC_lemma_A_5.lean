-- Prove2me | Theorems.hex_28.hex_d2.Thm_InfoPotentialQIC_lemma_A_5
-- name    : InfoPotentialQIC.lemma_A_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:20:59.325422+00:00
-- url     : https://prove2.me/theorems/28d2e7e4-68e3-5e55-84d9-c3a23c29e2de
-- title:
--   Lemma A.5 — first-order expansion of $\varphi_u(d_\omega(z))$ and $\kappa_u\ge1/2$
-- statement:
--   Let $d_0=1/9$ and $\ell=2/(3\sqrt3)$. For $u\in[1,2]$, $z\in[0,1/2]$ and $|\omega|\le1$,
--   $$\big|\varphi_u(d_\omega(z))-\varphi_u(d_0)+\kappa_uz\operatorname{Re}\omega\big|\le21z^2,$$
--   where
--   $$\kappa_u=\ell\varphi_u'(d_0)=\frac{2(u+1)^2(u+2)}{3\sqrt3\,u(1+u+u^2/9)^2}\ge\frac12 .$$
--
--   Differences from the source:
--   - encoding: κ_u = ℓφ′_u(d₀) = closed form ≥ 1/2 → κ_u is defined as ℓ·φ′_u(d₀) (`deriv`); the closed form and κ_u ≥ 1/2 are separate conjuncts for u ∈ [1, 2]; reason: same three claims
-- source:
--   Yao and Zhou, Information Potential: A Variational Approach to Quantum Information Complexity, arXiv:2609.39328v2, Lemma A.5, p. 30

import Mathlib
import Definitions.hex_3f.hex_8e.Def_InfoPotentialQIC_Reduced

open Matrix ComplexConjugate
open scoped ComplexOrder Kronecker

namespace InfoPotentialQIC

/-- Yao and Zhou, arXiv:2609.39328v2, Lemma A.5, p. 30. With `d₀ = 1/9` and `ℓ = 2/(3√3)`, for
`u ∈ [1, 2]`, `z ∈ [0, 1/2]` and `|ω| ≤ 1`,
`|φ_u(d_ω(z)) − φ_u(d₀) + κ_u z Re ω| ≤ 21 z²`, where
`κ_u = ℓ φ′_u(d₀) = 2(u + 1)²(u + 2) / (3√3 u (1 + u + u²/9)²) ≥ 1/2`. -/
theorem lemma_A_5 :
    (∀ u ∈ Set.Icc (1 : ℝ) 2, ∀ z ∈ Set.Icc (0 : ℝ) (1 / 2), ∀ ω : ℂ, ‖ω‖ ≤ 1 →
      |phiU u (dOmega ω z) - phiU u (1 / 9) + kappaU u * z * ω.re| ≤ 21 * z ^ 2) ∧
    (∀ u ∈ Set.Icc (1 : ℝ) 2,
      kappaU u = 2 * (u + 1) ^ 2 * (u + 2) / (3 * Real.sqrt 3 * u * (1 + u + u ^ 2 / 9) ^ 2)) ∧
    (∀ u ∈ Set.Icc (1 : ℝ) 2, 1 / 2 ≤ kappaU u) := by sorry

end InfoPotentialQIC
