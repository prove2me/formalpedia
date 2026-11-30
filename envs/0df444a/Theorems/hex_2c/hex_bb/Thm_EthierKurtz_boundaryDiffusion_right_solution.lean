-- Prove2me | Theorems.hex_2c.hex_bb.Thm_EthierKurtz_boundaryDiffusion_right_solution
-- name    : EthierKurtz.boundaryDiffusion_right_solution
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T14:06:12.478429+00:00
-- url     : https://prove2.me/theorems/2cbb7c23-735d-5a9c-93a8-867bcca5c53c
-- title:
--   Admissible solution of $\psi=G\psi$ at the right endpoint
-- statement:
--   Let $-\infty\le r_0<r_1\le\infty$, let $a,b$ be continuous on $I^\circ=(r_0,r_1)$ with $a>0$ there, and fix $r\in I^\circ$. Let $B(x)=\int_r^x 2b/a$ and let $(u(r_1),v(r_1))$ be the endpoint tests of Ethier–Kurtz (8.1.4)–(8.1.7) at the right endpoint. Let $q_1$ be a parameter with $q_1\in[0,1]$ whenever $r_1$ is regular.
--
--   Then there is a nonzero $C^2$ solution $\psi$ on $I^\circ$ of
--
--   $$
--   \psi=\frac a2\psi''+b\psi'
--   $$
--
--   with a finite limit $\ell=\lim_{x\to r_1}\psi(x)$ that satisfies the Feller boundary condition at $r_1$:
--
--   1. if $r_1$ is an **exit** endpoint ($u<\infty$, $v=\infty$), then $\ell=0$;
--   2. if $r_1$ is **regular** ($u,v<\infty$), then $L=\lim_{x\to r_1}e^{B(x)}\psi'(x)$ exists and $q_1\ell=-(1-q_1)L$.
--
--   For entrance and natural endpoints only the existence of the finite limit is asserted. This is Feller's construction of the solution of $\lambda u=Gu$ that is admissible at $r_1$ (with $\lambda=1$). It supplies one of the two fundamental solutions in the Green's function for the resolvent equation of Ethier–Kurtz, Chapter 8, Theorem 1.1.
--
--   **Formalization Note** Limits are taken along the filter of real points approaching $r_1$ from inside $(r_0,r_1)$, which also covers $r_1=+\infty$.
-- source:
--   Ethier and Kurtz, Markov Processes (Wiley 1986), Chapter 8, Section 1, equations (1.3)-(1.11) and proof of Theorem 1.1, pp. 366-367; Feller, The parabolic differential equations and the associated semi-groups of transformations, Ann. of Math. 55 (1952), Sections 9-12 (classification of boundaries via the solutions of lambda u = Gu).

import Definitions.hex_fe.hex_73.Def_EthierKurtz_diffusionBoundaryTests

open Filter MeasureTheory
open scoped Topology ENNReal

namespace EthierKurtz

theorem boundaryDiffusion_right_solution
    (r₀ r₁ : EReal) (hends : r₀ < r₁)
    (a b : ℝ → ℝ) (r : ℝ)
    (hr : r₀ < (r : EReal) ∧ (r : EReal) < r₁)
    (ha : ContinuousOn a {x : ℝ | r₀ < (x : EReal) ∧ (x : EReal) < r₁})
    (hb : ContinuousOn b {x : ℝ | r₀ < (x : EReal) ∧ (x : EReal) < r₁})
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x)
    (q₁ : ℝ)
    (hq₁ : (diffusionBoundaryTests a b r r₁).1 < ∞ → (diffusionBoundaryTests a b r r₁).2 < ∞ →
      q₁ ∈ Set.Icc (0 : ℝ) 1) :
    ∃ ψ : ℝ → ℝ,
      ContDiffOn ℝ 2 ψ {x : ℝ | r₀ < (x : EReal) ∧ (x : EReal) < r₁} ∧
      (∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ →
        ψ x = a x / 2 * deriv (deriv ψ) x + b x * deriv ψ x) ∧
      (∃ x : ℝ, r₀ < (x : EReal) ∧ (x : EReal) < r₁ ∧ ψ x ≠ 0) ∧
      ∃ ℓ : ℝ,
        Tendsto ψ (Filter.comap (fun x : ℝ => (x : EReal)) (𝓝[Set.Ioo r₀ r₁] r₁)) (𝓝 ℓ) ∧
        ((diffusionBoundaryTests a b r r₁).1 < ∞ → (diffusionBoundaryTests a b r r₁).2 = ∞ →
          ℓ = 0) ∧
        ((diffusionBoundaryTests a b r r₁).1 < ∞ → (diffusionBoundaryTests a b r r₁).2 < ∞ →
          ∃ L : ℝ, Tendsto (fun x => Real.exp (boundaryDriftPrimitive a b r x) * deriv ψ x)
            (Filter.comap (fun x : ℝ => (x : EReal)) (𝓝[Set.Ioo r₀ r₁] r₁)) (𝓝 L) ∧
            q₁ * ℓ = -1 * (1 - q₁) * L) := by sorry
