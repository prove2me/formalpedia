-- Prove2me | Theorems.hex_40.hex_8f.Thm_FiniteEnergyPlane_hasDerivAt_of_tendstoUniformly_slope
-- name    : FiniteEnergyPlane.hasDerivAt_of_tendstoUniformly_slope
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-29T23:16:01.584335+00:00
-- url     : https://prove2.me/theorems/408f5c3e-50d3-555c-b0f2-f1397c90daa1
-- title:
--   Uniform convergence of difference quotients along a sequence gives the derivative
-- statement:
--   Let $E$ be a real Banach space and let $g:\mathbb{R}\to E$ be continuous. Let $(\alpha_j)$ be a sequence of nonzero reals with $\alpha_j\to 0$, and suppose that the difference quotients
--   $$\frac{g(\beta+\alpha_j)-g(\beta)}{\alpha_j}$$
--   converge to a function $h:\mathbb{R}\to E$ uniformly in $\beta\in\mathbb{R}$. Then $g$ is differentiable everywhere and $g'(\beta)=h(\beta)$ for every $\beta\in\mathbb{R}$.
--
--   The hypothesis only involves one sequence of increments, not all small increments. This is used to turn uniform convergence of difference quotients along a sequence of rotation angles into pointwise differentiability in the angle.
--
--   **Formalization Note** The difference quotient is written `(α j)⁻¹ • (g (β + α j) - g β)`, and uniform convergence is `TendstoUniformly` on all of `ℝ` along `atTop`. The conclusion is `HasDerivAt g (h β) β` for every `β`. Continuity of `h` is not assumed.
-- source:
--   Standard real analysis; helper for the SFT XIII disk Riemann-Hilbert boundary regularity chain

import Mathlib

namespace FiniteEnergyPlane

open Filter Topology

/-- Let `g : ℝ → E` be continuous, `α_j ≠ 0` with `α_j → 0`, and suppose the difference quotients
`(g (· + α_j) - g) / α_j` converge uniformly on `ℝ` to `h`. Then `g` has derivative `h β` at every `β`. -/
theorem hasDerivAt_of_tendstoUniformly_slope {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (g h : ℝ → E) (hg : Continuous g) (α : ℕ → ℝ) (hα0 : ∀ j, α j ≠ 0)
    (hα : Tendsto α atTop (𝓝 0))
    (hq : TendstoUniformly (fun j β => (α j)⁻¹ • (g (β + α j) - g β)) h atTop) :
    ∀ β, HasDerivAt g (h β) β := by
  sorry

end FiniteEnergyPlane
