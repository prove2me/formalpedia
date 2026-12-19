-- Prove2me | Theorems.hex_06.hex_90.Thm_FiniteEnergyPlane_exists_shift_expClose_of_expDecay_fderiv
-- name    : FiniteEnergyPlane.exists_shift_expClose_of_expDecay_fderiv
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-19T08:00:21.841168+00:00
-- url     : https://prove2.me/theorems/06907ff7-26de-5259-b837-a742f1e8513f
-- title:
--   Two ends converging exponentially near a nondegenerate orbit agree up to a small shift
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb R^{2n+2}$ be strictly star-shaped with Reeb field $R$, $P=(x,T)$ a nondegenerate periodic Reeb orbit ($T$ need not be the least period), $\mu>0$ and $K\in\mathbb R$. There is $K'$ such that for every $\kappa>0$ there is $\eta>0$ with the following property.
--
--   Let $v,v_0:(s_0,\infty)\times\mathbb R\to\mathbb R\times S$ be smooth and $1$-periodic in $t$, and suppose that $g=v$ and $g=v_0$, with $S$-component $w_g$, satisfy
--   $$\|\partial_sg-(-T,0)\|\le Ke^{-\mu(s-s_0)},\qquad\|\partial_tg-(0,-T\,R(w_g))\|\le Ke^{-\mu(s-s_0)}.$$
--   Suppose also that $v_0(s,t)-(-Ts+d_0,\,x(-Tt+c_0))\to0$ uniformly in $t$ as $s\to\infty$ and that $\|v-v_0\|\le\eta$ everywhere. Then there is $c\in\mathbb R^2$ with $\|c\|<\kappa$ such that for all $q=(s,t)$ with $s\ge s_0+1$
--   $$\|v(q)-v_0(q+c)\|\le K'e^{-\mu(s-s_0)},\qquad\|Dv(q)-D(v_0(\cdot+c))(q)\|\le K'e^{-\mu(s-s_0)}.$$
--
--   **Role.** Comparison of two cylindrical ends over the same nondegenerate orbit, multiply covered or not. The constant $K'$ does not depend on the maps or on $\kappa$. The Cauchy–Riemann equation is not assumed.
--
--   **Formalization note.** The limit of $v$ as $s\to\infty$ is not a hypothesis.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectisations III: Fredholm theory (1999), Section 11; H. Hofer, K. Wysocki, E. Zehnder, Finite energy cylinders of small area, Ergodic Theory Dynam. Systems 22 (2002)

import Definitions.hex_98.hex_ce.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff Real

/-- Let `P = (x, T)` be a nondegenerate periodic Reeb orbit, `μ > 0` and `K` real. There is `K'` such that for every
`κ > 0` there is `η > 0` with the following property. Let `v, v₀` be smooth maps `(s₀, ∞) × ℝ → ℝ × S`, `1`-periodic
in `t`, with `‖∂ₛg - (-T, 0)‖, ‖∂ₜg - (0, -T R(w_g))‖ ≤ K e^{-μ(s - s₀)}` for `g = v, v₀`. If
`v₀ - (-Ts + d₀, x(-Tt + c₀)) → 0` uniformly and `v, v₀` are `η`-close, then for some shift `c` with `‖c‖ < κ`, `v` and
`v₀(· + c)` and their first derivatives differ by at most `K' e^{-μ(s - s₀)}` for `s ≥ s₀ + 1`. -/
theorem exists_shift_expClose_of_expDecay_fderiv {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (P : ReebOrbit H) (hP : P.IsNondegenerate) (K μ : ℝ)
    (hμ : 0 < μ) :
    ∃ K' : ℝ, ∀ κ : ℝ, 0 < κ → ∃ η : ℝ, 0 < η ∧
      ∀ (s₀ d₀ c₀ : ℝ) (v v₀ : ℝ × ℝ → ℝ × V n),
      (∀ g ∈ ({v, v₀} : Set (ℝ × ℝ → ℝ × V n)), ContDiffOn ℝ ∞ g (Ioi s₀ ×ˢ univ) ∧
        ∀ s > s₀, ∀ t : ℝ, g (s, t + 1) = g (s, t) ∧ H (g (s, t)).2 = 1 ∧
          ‖fderiv ℝ g (s, t) (1, 0) - (-P.T, 0)‖ ≤ K * Real.exp (-(μ * (s - s₀))) ∧
          ‖fderiv ℝ g (s, t) (0, 1) - (0, (-P.T) • reeb H (g (s, t)).2)‖ ≤
            K * Real.exp (-(μ * (s - s₀)))) →
      TendstoZeroUnif (fun q : ℝ × ℝ => v₀ q - (-P.T * q.1 + d₀, P.x (-P.T * q.2 + c₀))) →
      (∀ s > s₀, ∀ t : ℝ, dist (v (s, t)) (v₀ (s, t)) ≤ η) →
      ∃ c : ℝ × ℝ, ‖c‖ < κ ∧ ∀ q : ℝ × ℝ, s₀ + 1 ≤ q.1 →
        dist (v q) (v₀ (q + c)) ≤ K' * Real.exp (-(μ * (q.1 - s₀))) ∧
          ‖fderiv ℝ v q - fderiv ℝ (fun q' => v₀ (q' + c)) q‖ ≤
            K' * Real.exp (-(μ * (q.1 - s₀))) := by
  sorry

end FiniteEnergyPlane
