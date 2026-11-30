-- Prove2me | Theorems.hex_1b.hex_e1.Thm_FoundationsML_ModelSelection_zhang_constants_hinge_exp_sharp
-- name    : FoundationsML.ModelSelection.zhang_constants_hinge_exp_sharp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:27:29.583524+00:00
-- url     : https://prove2.me/theorems/1be156e6-e5d8-5b0e-908f-4af063bd6156
-- title:
--   Theorem 4.7 constants are sharp: $c=\frac12$ for the hinge loss and $c=\frac1{\sqrt2}$ for the exponential loss
-- statement:
--   The constants $c=\frac12$ (hinge loss) and $c=\frac1{\sqrt2}$ (exponential loss) in Theorem 4.7 cannot be improved.
--
--   Theorem 4.7 assumes that, for some $s\ge1$ and $c>0$, every $x$ satisfies
--   $$|h^*(x)|^s\le c^s\big(\Phi(0)-L_\Phi(x,h^*_\Phi(x))\big),\qquad(\star)$$
--   where $h^*(x)=\eta(x)-\frac12$ is the Bayes score, $L_\Phi(x,u)=\eta(x)\Phi(-u)+(1-\eta(x))\Phi(u)$, and $h^*_\Phi(x)$ is a minimizer of $L_\Phi(x,\cdot)$. It then concludes $R(h)-R^*\le 2c\,(\mathcal L_\Phi(h)-\mathcal L^*_\Phi)^{1/s}$. On p. 77 the book lists the hinge loss $\Phi(u)=\max(0,1+u)$ with $s=1,c=\frac12$ and the exponential loss $\Phi(u)=e^u$ with $s=2,c=\frac1{\sqrt2}$. This theorem shows both constants are optimal:
--
--   1. **Hinge loss.** For every $0\le c<\frac12$ there are $\eta\in[0,1]$ and a minimizer $u$ of $L_\Phi$ with $|\eta-\frac12|>c\,(L_\Phi(0)-L_\Phi(u))$. Take $\eta=1$.
--   2. **Exponential loss.** For every $0\le c<\frac1{\sqrt2}$ there are $\eta\in[0,1]$ and a minimizer $u$ of $L_\Phi$ with $|\eta-\frac12|^2>c^2\,(L_\Phi(0)-L_\Phi(u))$. Take $\eta$ close enough to $\frac12$.
--
--   Hence condition $(\star)$, and with it the excess-error bound of Theorem 4.7 obtained through it, cannot be applied with smaller constants for these losses. This is a single point $x$ (here $\mathcal X$ a one-point space) at which $(\star)$ fails.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Theorem 4.7 (p. 76) and the list of losses with their constants s, c (p. 77)

import Mathlib
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore

namespace FoundationsML.ModelSelection

/-- The constants of Theorem 4.7 for the hinge and exponential losses are optimal (Mohri,
Rostamizadeh & Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018, Theorem 4.7 and the
list of losses, p. 77): for the hinge loss (`s = 1`) no `c < 1/2`, and for the exponential loss
(`s = 2`) no `c < 1/√2`, satisfies `|h*(x)|^s ≤ c^s (Φ(0) − L_Φ(x, h*_Φ(x)))` for all `η(x) ∈ [0,1]`. -/
theorem zhang_constants_hinge_exp_sharp :
    (∀ c : ℝ, 0 ≤ c → c < 1 / 2 → ∃ η₀ : ℝ, η₀ ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ u : ℝ,
      (∀ v, PhiLossPointwise (fun _ : Unit => η₀) (fun t => max 0 (1 + t)) () u ≤
        PhiLossPointwise (fun _ : Unit => η₀) (fun t => max 0 (1 + t)) () v) ∧
      c ^ (1 : ℝ) * (PhiLossPointwise (fun _ : Unit => η₀) (fun t => max 0 (1 + t)) () 0 -
        PhiLossPointwise (fun _ : Unit => η₀) (fun t => max 0 (1 + t)) () u) <
        |BayesScore (fun _ : Unit => η₀) ()| ^ (1 : ℝ)) ∧
    (∀ c : ℝ, 0 ≤ c → c < 1 / Real.sqrt 2 → ∃ η₀ : ℝ, η₀ ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ u : ℝ,
      (∀ v, PhiLossPointwise (fun _ : Unit => η₀) Real.exp () u ≤
        PhiLossPointwise (fun _ : Unit => η₀) Real.exp () v) ∧
      c ^ (2 : ℝ) * (PhiLossPointwise (fun _ : Unit => η₀) Real.exp () 0 -
        PhiLossPointwise (fun _ : Unit => η₀) Real.exp () u) <
        |BayesScore (fun _ : Unit => η₀) ()| ^ (2 : ℝ)) := by sorry

end FoundationsML.ModelSelection
