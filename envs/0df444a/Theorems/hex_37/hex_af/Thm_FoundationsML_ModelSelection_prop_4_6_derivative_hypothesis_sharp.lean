-- Prove2me | Theorems.hex_37.hex_af.Thm_FoundationsML_ModelSelection_prop_4_6_derivative_hypothesis_sharp
-- name    : FoundationsML.ModelSelection.prop_4_6_derivative_hypothesis_sharp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:55:31.704306+00:00
-- url     : https://prove2.me/theorems/37aff257-8ae0-4d0a-8d29-57365b815a93
-- title:
--   Prop. 4.6 is sharp: $\Phi=\max(0,u)$ and $\Phi=\max(0,u)^2$ make $h^*_\Phi=0$ optimal for every $\eta$
-- statement:
--   Proposition 4.6 is sharp: the differentiability hypothesis and $\Phi'(0)>0$ are both needed.
--
--   Proposition 4.6 assumes that $\Phi$ is convex, non-decreasing, and differentiable at $0$ with $\Phi'(0)>0$. It concludes that every $\Phi$-Bayes solution has the sign of the Bayes score: $h^*_\Phi(x)>0$ iff $h^*(x)>0$, and $h^*_\Phi(x)=0$ iff $h^*(x)=\eta(x)-\frac12=0$. This theorem shows that each of the last two hypotheses is necessary.
--
--   1. **Not differentiable at $0$.** $\Phi(u)=\max(0,u)$ is convex and non-decreasing but not differentiable at $0$. For every $\eta\in[0,1]$ and every $v\in\mathbb R$, $$\eta\Phi(-0)+(1-\eta)\Phi(0)=0\ \le\ \eta\Phi(-v)+(1-\eta)\Phi(v).$$
--   2. **Differentiable with $\Phi'(0)=0$.** $\Phi(u)=\max(0,u)^2$ is convex, non-decreasing, and differentiable at $0$ with $\Phi'(0)=0$. The same minimality of $u=0$ holds for every $\eta\in[0,1]$.
--
--   In both cases $u=0$ is a minimizer of $u\mapsto L_\Phi(x,u)$ whatever the value of $\eta(x)$. So $h^*_\Phi\equiv0$ is an admissible $\Phi$-Bayes solution. Yet when $\eta(x)=\frac34$, say, $h^*(x)=\frac14>0$ while $h^*_\Phi(x)=0$, and the conclusion of Proposition 4.6 fails.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Proposition 4.6 (p. 75)

import Mathlib

open Asymptotics Filter Topology

namespace FoundationsML.ModelSelection

/-- The hypothesis "Φ differentiable at 0 with Φ'(0) > 0" of Proposition 4.6 cannot be dropped
(Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018, p. 75):
`Φ(u) = max(0, u)` is convex and non-decreasing but not differentiable at `0`, and
`Φ(u) = max(0, u)^2` is convex, non-decreasing and differentiable at `0` with `Φ'(0) = 0`; for
both, `u = 0` minimizes `η Φ(−u) + (1 − η) Φ(u)` for every `η ∈ [0,1]`, so `h*_Φ = 0` is a valid
Φ-Bayes solution even when `h* = η − 1/2 ≠ 0`. -/
theorem prop_4_6_derivative_hypothesis_sharp :
    (ConvexOn ℝ Set.univ (fun u : ℝ => max 0 u) ∧ Monotone (fun u : ℝ => max 0 u) ∧
      ¬ DifferentiableAt ℝ (fun u : ℝ => max 0 u) 0 ∧
      ∀ η : ℝ, η ∈ Set.Icc (0 : ℝ) 1 → ∀ v : ℝ,
        η * max 0 (-(0 : ℝ)) + (1 - η) * max 0 (0 : ℝ) ≤ η * max 0 (-v) + (1 - η) * max 0 v) ∧
    (ConvexOn ℝ Set.univ (fun u : ℝ => (max 0 u) ^ 2) ∧ Monotone (fun u : ℝ => (max 0 u) ^ 2) ∧
      HasDerivAt (fun u : ℝ => (max 0 u) ^ 2) 0 0 ∧
      ∀ η : ℝ, η ∈ Set.Icc (0 : ℝ) 1 → ∀ v : ℝ,
        η * (max 0 (-(0 : ℝ))) ^ 2 + (1 - η) * (max 0 (0 : ℝ)) ^ 2 ≤
          η * (max 0 (-v)) ^ 2 + (1 - η) * (max 0 v) ^ 2) := by sorry

end FoundationsML.ModelSelection
