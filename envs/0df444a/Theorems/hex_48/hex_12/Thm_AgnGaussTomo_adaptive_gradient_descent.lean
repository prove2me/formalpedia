-- Prove2me | Theorems.hex_48.hex_12.Thm_AgnGaussTomo_adaptive_gradient_descent
-- name    : AgnGaussTomo.adaptive_gradient_descent
-- status  : Proved
-- author  : @Senrui Chen
-- created : 2026-12-09T01:42:35.738681+00:00
-- url     : https://prove2.me/theorems/48121068-9280-5e34-b8c1-dd6e3e527489
-- title:
--   Adaptive finite-outcome projective gradient descent in the local Bargmann chart
-- statement:
--   Fix a target gradient error $0<\eta<1$, a failure probability $0<\delta<1/2$, and a number of steps $T\ge0$. There exists an adaptive seeded-projective scheme on $n$ modes with a finite outcome alphabet. For an absolute constant $C$ its copy count is at most
--   $$C(n+1)^2\eta^{-2} T\log(2(T+1)/\delta).$$
--   The same scheme applies to every input state $\rho$. Let $f_\rho$ denote its infidelity objective in the Bargmann chart. Assume $0<R\le1/8$, $\eta\le R/4$, and that $f_\rho$ has a stationary point $\theta_*$ of norm at most $R/4$. Assume $f_\rho$ and its gradient are differentiable on the radius-$R$ ball and $\|D\nabla f_\rho-2I\|\le1$ throughout that ball. With probability at least $1-\delta$, the returned parameter $\widehat\theta$ has norm at most $R/2$ and satisfies
--   $$f_\rho(\widehat\theta)-f_\rho(\theta_*)\le 3(2^{-T}\|\theta_*\|+\eta)^2.$$
-- source:
--   Auxiliary adaptive gradient-descent lemma for Arulandu, Chen, Chen, Li and Ma, Finding Gaussian Structure in Bosonic States, arXiv:2610.06810, Proposition 3.15 and Lemma 3.16. The Hilbert mean bound uses McDiarmid concentration from StatLean/Stat-Lean, revision b972a0814e305fc132179660e3b2f9f1bfaf5b92.

import Mathlib
import Definitions.hex_63.hex_e9.Def_AgnGaussTomo_fobj
import Definitions.hex_93.hex_6a.Def_AgnGaussTomo_Succeeds
import Definitions.hex_ea.hex_0b.Def_AgnGaussTomo_IsSeededProjective

open AgnGaussTomo BosonicLearn
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)

theorem AgnGaussTomo.adaptive_gradient_descent :
    ∃ C : ℝ, 0 < C ∧ ∀ (n T : ℕ) (η δ : ℝ), 0 < η → η < 1 → 0 < δ → δ < 1/2 →
      ∃ (N a b : ℕ) (S : AdaptiveScheme n N (Fin a × Fin b))
        (est : (Fin N → Fin a × Fin b) → Pspace n),
        (N : ℝ) ≤ C * (n+1:ℝ)^2 / η^2 * T * Real.log (2*((T:ℝ)+1)/δ) ∧
        IsProjectiveScheme S ∧ ∀ (ρ : State (Occupation (Fin n))) (R : ℝ) (θ : Pspace n),
        0 < R → R ≤ 1/8 → η ≤ R/4 → ‖θ‖ ≤ R/4 → gradient (fobj ρ.coefficients) θ = 0 →
        (∀ y : Pspace n, ‖y‖ ≤ R → DifferentiableAt ℝ (fobj ρ.coefficients) y) →
        (∀ y : Pspace n, ‖y‖ ≤ R → DifferentiableAt ℝ (gradient (fobj ρ.coefficients)) y) →
        (∀ y : Pspace n, ‖y‖ ≤ R →
          ‖fderiv ℝ (gradient (fobj ρ.coefficients)) y - (2:ℝ) • ContinuousLinearMap.id ℝ (Pspace n)‖ ≤ 1) →
        Succeeds S ρ.coefficients (fun h => ‖est h‖ ≤ R/2 ∧
          fobj ρ.coefficients (est h) - fobj ρ.coefficients θ ≤
            3 * ((1/2:ℝ)^T * ‖θ‖ + η)^2) δ := by sorry
