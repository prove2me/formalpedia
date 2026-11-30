-- Prove2me | Theorems.hex_1a.hex_8c.Thm_EthierKurtz_heat_potential_D2_lp
-- name    : EthierKurtz.heat_potential_D2_lp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:33:39.685937+00:00
-- url     : https://prove2.me/theorems/1a8cf290-f7ba-4463-96ea-910c44b33400
-- title:
--   Parabolic Calderón–Zygmund bound $\|D_x^2 R_\lambda g\|_p\le A\|g\|_p$ for the heat resolvent
-- statement:
--   This is the parabolic Calderón–Zygmund estimate for the resolvent of the backward heat operator, written in terms of the heat potential.
--
--   Let $d\ge 0$, let $\lambda>0$, and let $\gamma_d(y)=(2\pi)^{-d/2}e^{-|y|^2/2}$ be the standard Gaussian density on $\mathbb R^d$. For a smooth compactly supported function $h$ on space-time $\mathbb R\times\mathbb R^d$ define the heat potential
--   $$
--   (R_\lambda h)(t,x)=\int_0^\infty\!\!\int_{\mathbb R^d} e^{-\lambda s}\,\gamma_d(y)\,h\big(t+s,\;x+\sqrt s\,y\big)\,dy\,ds ,
--   $$
--   which is the solution $u$ of $\partial_t u+\tfrac12\Delta_x u-\lambda u=-h$ decaying at infinity.
--
--   **Theorem.** For every $p\in(1,\infty)$ and all spatial indices $a,b\in\{1,\dots,d\}$ there is a constant $A=A(d,a,b,p)<\infty$, independent of $\lambda$, such that for every $\lambda>0$ and every $g\in C_c^\infty(\mathbb R\times\mathbb R^d)$,
--   $$
--   \big\|R_\lambda(\partial_{x_a}\partial_{x_b} g)\big\|_{L^p(\mathbb R\times\mathbb R^d)}\le A\,\|g\|_{L^p(\mathbb R\times\mathbb R^d)} .
--   $$
--   Equivalently, the second spatial derivatives $\partial_{x_a}\partial_{x_b}R_\lambda g$ of the resolvent are bounded on $L^p$ uniformly in $\lambda$.
--
--   This is the analytic input behind Krylov-type occupation estimates for diffusions with measurable drift: it controls $\|D_x^2 u\|_p$ for the resolvent of the heat operator by $\|g\|_p$, the key step in Krylov's $W^{1,2}_p$ theory of parabolic equations.
--
--   **Formalization Note.** The integrand $\partial_{x_a}\partial_{x_b}g$ is written as the iterated Fréchet derivative of $g$ in the directions $(0,e_a)$ and $(0,e_b)$; the double integral is over the product measure $ds|_{(0,\infty)}\otimes dy$, and the Lebesgue measure on $\mathbb R\times\mathbb R^d$ is the product of the volumes.
-- source:
--   N. V. Krylov, Lectures on Elliptic and Parabolic Equations in Sobolev Spaces, AMS Graduate Studies in Mathematics 96 (2008), Chapter 4 (parabolic Calderón–Zygmund estimate for the heat equation, Theorem 4.3.x: ||D^2 u||_p <= N ||f||_p for u_t + Δu - λu = f, N independent of λ); used in Ethier–Kurtz, Markov Processes (1986), Ch. 8 §3 via Krylov estimates

import Mathlib

open MeasureTheory
open scoped NNReal ENNReal ContDiff

namespace EthierKurtz

theorem heat_potential_D2_lp (d : ℕ) (a b : Fin d) (p : ℝ) (hp : 1 < p) :
    ∃ A : ℝ≥0, ∀ lam : ℝ, 0 < lam →
      ∀ g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
        eLpNorm (fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
            ∫ q : ℝ × EuclideanSpace ℝ (Fin d),
              (Real.exp (-(lam * q.1)) *
                  ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-(1 / 2) * ‖q.2‖ ^ 2))) •
                fderiv ℝ (fun w => fderiv ℝ g w ((0 : ℝ), EuclideanSpace.single a (1 : ℝ)))
                  (z + (q.1, Real.sqrt q.1 • q.2)) ((0 : ℝ), EuclideanSpace.single b (1 : ℝ))
              ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod volume))
          (ENNReal.ofReal p) volume ≤ A * eLpNorm g (ENNReal.ofReal p) volume := by sorry

end EthierKurtz
