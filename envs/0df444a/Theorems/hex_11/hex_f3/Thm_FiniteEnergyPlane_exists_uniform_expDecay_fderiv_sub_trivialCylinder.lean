-- Prove2me | Theorems.hex_11.hex_f3.Thm_FiniteEnergyPlane_exists_uniform_expDecay_fderiv_sub_trivialCylinder
-- name    : FiniteEnergyPlane.exists_uniform_expDecay_fderiv_sub_trivialCylinder
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-19T08:00:21.300654+00:00
-- url     : https://prove2.me/theorems/11f3fac5-05cc-5d95-8b85-42bf24b73fc8
-- title:
--   Uniform exponential convergence of the derivative on cylindrical ends near a nondegenerate orbit
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb R^{2n+2}$ be strictly star-shaped, $P=(x,T)$ a nondegenerate periodic Reeb orbit, $m>0$ and $B\in\mathbb R$. There are $\theta>0$, $\mu>0$ and $K$ such that the following holds for **every** $J$ with
--   $$m\|y\|^2\le\omega_0(y,J(q)y),\qquad \|J(q)y\|\le B\|y\|\qquad(q\in S,\ y\in\xi_q),$$
--   every $s_0\in\mathbb R$ and every smooth $v=(a,w):(s_0,\infty)\times\mathbb R\to\mathbb R\times S$ that is $1$-periodic in $t$. Suppose
--
--   * $\partial_sa=\lambda_w(\partial_tw)$, $\partial_ta=-\lambda_w(\partial_sw)$ and $\pi\partial_sw+J(w)\pi\partial_tw=0$, where $\pi y=y-\lambda(y)R$;
--   * the derivatives of $v$ of orders $1,2,3$ are bounded by $B$;
--   * for every $s>s_0$ there is $c$ with $\|w(s,t)-x(-Tt+c)\|\le\theta$ and $\|\partial_tw(s,t)+T\,R(x(-Tt+c))\|\le\theta$ for all $t$.
--
--   Then, for all $s>s_0$ and all $t$,
--   $$\|\partial_sv-(-T,0)\|\le Ke^{-\mu(s-s_0)},\qquad \|\partial_tv-(0,-T\,R(w))\|\le Ke^{-\mu(s-s_0)}.$$
--
--   **Role.** The published exponential estimates on cylindrical ends are stated for one curve, with constants depending on it. Here $\theta,\mu,K$ depend only on $(H,P,m,B)$, so the estimate is uniform over families of curves and of almost complex structures.
--
--   **Formalization note.** The derivative bounds are on `iteratedFDeriv ℝ k v`, $k=1,2,3$. The phase $c$ may depend on $s$, and no limit as $s\to\infty$ is assumed.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectisations III: Fredholm theory (1999), Section 11; H. Hofer, K. Wysocki, E. Zehnder, Finite energy cylinders of small area, Ergodic Theory Dynam. Systems 22 (2002)

import Definitions.hex_98.hex_ce.Def_FiniteEnergyPlane_Asymptotics
import Definitions.hex_10.hex_9f.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff Real

/-- Exponential convergence with constants independent of the curve and of `J`. Let `P = (x, T)` be a
nondegenerate periodic Reeb orbit and `m > 0`, `B` real. There are `θ, μ > 0` and `K` such that for every `J` with
`m ‖y‖² ≤ ω₀(y, J y)` and `‖J y‖ ≤ B ‖y‖` on `ξ` over `S`, every `s₀` and every smooth `v = (a, w)` on `(s₀, ∞) × ℝ`,
`1`-periodic in `t`, with values in `ℝ × S`, satisfying `∂ₛa = λ_w(∂ₜw)`, `∂ₜa = -λ_w(∂ₛw)`, `π∂ₛw + J(w)π∂ₜw = 0`, with
derivatives of orders `1, 2, 3` bounded by `B` and with every slice `θ`-close in `C¹` to some `t ↦ x(-Tt + c)`,
one has `‖∂ₛv - (-T, 0)‖, ‖∂ₜv - (0, -T R(w))‖ ≤ K e^{-μ(s - s₀)}`. -/
theorem exists_uniform_expDecay_fderiv_sub_trivialCylinder {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (P : ReebOrbit H) (hP : P.IsNondegenerate) (m B : ℝ)
    (hm : 0 < m) :
    ∃ θ : ℝ, 0 < θ ∧ ∃ μ : ℝ, 0 < μ ∧ ∃ K : ℝ, ∀ J : V n → V n →L[ℝ] V n,
      (∀ x ∈ energySurface H, ∀ y : V n, IsInXi H x y →
        m * ‖y‖ ^ 2 ≤ omega0 y (J x y) ∧ ‖J x y‖ ≤ B * ‖y‖) →
      ∀ (s₀ : ℝ) (v : ℝ × ℝ → ℝ × V n), ContDiffOn ℝ ∞ v (Ioi s₀ ×ˢ univ) →
      (∀ s > s₀, ∀ t : ℝ, v (s, t + 1) = v (s, t) ∧ H (v (s, t)).2 = 1 ∧
        (fderiv ℝ v (s, t) (1, 0)).1 = liouville (v (s, t)).2 (fderiv ℝ v (s, t) (0, 1)).2 ∧
        (fderiv ℝ v (s, t) (0, 1)).1 = -liouville (v (s, t)).2 (fderiv ℝ v (s, t) (1, 0)).2 ∧
        piXi H (v (s, t)).2 (fderiv ℝ v (s, t) (1, 0)).2 +
          J (v (s, t)).2 (piXi H (v (s, t)).2 (fderiv ℝ v (s, t) (0, 1)).2) = 0 ∧
        ∀ k ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ k v (s, t)‖ ≤ B) →
      (∀ s > s₀, ∃ c : ℝ, ∀ t : ℝ, ‖(v (s, t)).2 - P.x (-P.T * t + c)‖ ≤ θ ∧
        ‖(fderiv ℝ v (s, t) (0, 1)).2 - (-P.T) • reeb H (P.x (-P.T * t + c))‖ ≤ θ) →
      ∀ s > s₀, ∀ t : ℝ,
        ‖fderiv ℝ v (s, t) (1, 0) - (-P.T, 0)‖ ≤ K * Real.exp (-(μ * (s - s₀))) ∧
        ‖fderiv ℝ v (s, t) (0, 1) - (0, (-P.T) • reeb H (v (s, t)).2)‖ ≤
          K * Real.exp (-(μ * (s - s₀))) := by
  sorry

end FiniteEnergyPlane
