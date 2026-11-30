-- Prove2me | Theorems.hex_3d.hex_f8.Thm_FiniteEnergyPlane_hasDerivAt_rotate_of_tendstoUniformlyOn
-- name    : FiniteEnergyPlane.hasDerivAt_rotate_of_tendstoUniformlyOn
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-29T22:03:25.022496+00:00
-- url     : https://prove2.me/theorems/3df8cf5a-5316-4202-94fb-c556acc03df5
-- title:
--   Uniform limits of twisted rotation increments along a sequence are twisted angular derivatives
-- statement:
--   Let $D$ be the closed unit disk, $k\in\mathbb{Z}$, $v,u$ continuous on $D$, and $\alpha_j\ne0$ with $\alpha_j\to0$. If
--   $$\frac{e^{-ik\alpha_j}\,v(e^{i\alpha_j}\cdot)-v}{\alpha_j}\to u\quad\text{uniformly on }D,$$
--   then for every $z\in D$ the function $\alpha\mapsto e^{-ik\alpha}\,v(e^{i\alpha}z)$ is differentiable at $\alpha=0$ with derivative $u(z)$.
--
--   Role: shows that a uniform limit of twisted rotation increments along one sequence of angles is the full twisted angular derivative, at interior and boundary points alike.
--
--   **Formalization Note** $D$ is `closedBall 0 1`. $e^{i\alpha}$ is `Complex.exp ((α : ℂ) * Complex.I)` and $e^{-ik\alpha}$ is `Complex.exp (-((k : ℂ) * α) * Complex.I)`. Uniform convergence is `TendstoUniformlyOn` with filter `atTop`; the derivative is `HasDerivAt` in the real variable $\alpha$ at $0$.
-- source:
--   Elementary real analysis

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Let `k ∈ ℤ`, `v` and `u` continuous on the closed unit disk `D`, and `α_j ≠ 0` with `α_j → 0`. If
`(e^{-ikα_j} v(e^{iα_j} ·) - v) / α_j → u` uniformly on `D`, then for every `z ∈ D` the function
`α ↦ e^{-ikα} v(e^{iα} z)` has derivative `u(z)` at `α = 0`. -/
theorem hasDerivAt_rotate_of_tendstoUniformlyOn (k : ℤ) (v u : ℂ → ℂ)
    (hv : ContinuousOn v (closedBall 0 1)) (hu : ContinuousOn u (closedBall 0 1))
    (α : ℕ → ℝ) (hα0 : ∀ j, α j ≠ 0) (hα : Tendsto α atTop (𝓝 0))
    (hq : TendstoUniformlyOn (fun j z => (Complex.exp (-((k : ℂ) * α j) * Complex.I) *
        v (Complex.exp ((α j : ℂ) * Complex.I) * z) - v z) / (α j : ℂ)) u atTop (closedBall 0 1)) :
    ∀ z ∈ closedBall (0 : ℂ) 1, HasDerivAt
      (fun a : ℝ => Complex.exp (-((k : ℂ) * a) * Complex.I) * v (Complex.exp ((a : ℂ) * Complex.I) * z))
      (u z) 0 := by
  sorry

end FiniteEnergyPlane
