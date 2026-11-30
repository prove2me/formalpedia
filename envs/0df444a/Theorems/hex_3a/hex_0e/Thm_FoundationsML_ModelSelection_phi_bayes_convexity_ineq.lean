-- Prove2me | Theorems.hex_3a.hex_0e.Thm_FoundationsML_ModelSelection_phi_bayes_convexity_ineq
-- name    : FoundationsML.ModelSelection.phi_bayes_convexity_ineq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T05:08:10.054948+00:00
-- url     : https://prove2.me/theorems/3a0e91ea-1224-47a7-b084-917e5d3080ee
-- title:
--   Convexity inequality $\Phi(-2h^*(x)u)\le L_\Phi(x,u)$ (Eq. 4.12)
-- statement:
--   The convexity inequality (4.12) used in the proof of Theorem 4.7.
--
--   Let $\Phi:\mathbb R\to\mathbb R$ be convex, let $x$ be a point with conditional label probability $\eta(x)\in[0,1]$, and let $h^*(x)=\eta(x)-\tfrac12$. Then for every $u\in\mathbb R$,
--   $$\Phi\big(-2h^*(x)\,u\big)=\Phi\big((1-2\eta(x))u\big)\le\eta(x)\Phi(-u)+(1-\eta(x))\Phi(u)=L_\Phi(x,u). \tag{4.12}$$
--
--   In the proof of Theorem 4.7, it is applied with $u=h(x)$ on the set $\{h(x)h^*(x)\le0\}$, where the left-hand argument is nonnegative, to compare $\Phi(0)$ with the pointwise $\Phi$-loss of $h$.
--
--   **Formalization Note.** $L_\Phi(x,u)$ is `PhiLossPointwise η Φ x u` and $h^*$ is `BayesScore η`.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.7, proof of Theorem 4.7, inequality (4.12), p. 76

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise

namespace FoundationsML.ModelSelection

/-- Inequality (4.12) of Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine Learning*,
2nd ed., 2018, p. 76: for convex `Φ`, `Φ(−2 h*(x) u) ≤ L_Φ(x, u)` for every score `u`, where
`h*(x) = η(x) − 1/2`. -/
theorem phi_bayes_convexity_ineq {X : Type*} (η : X → ℝ) (Φ : ℝ → ℝ) (hΦconv : ConvexOn ℝ Set.univ Φ)
    (x : X) (hη : η x ∈ Set.Icc (0 : ℝ) 1) (u : ℝ) :
    Φ (-2 * BayesScore η x * u) ≤ PhiLossPointwise η Φ x u := by sorry

end FoundationsML.ModelSelection
