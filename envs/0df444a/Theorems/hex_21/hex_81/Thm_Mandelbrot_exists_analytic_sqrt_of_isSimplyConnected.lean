-- Prove2me | Theorems.hex_21.hex_81.Thm_Mandelbrot_exists_analytic_sqrt_of_isSimplyConnected
-- name    : Mandelbrot.exists_analytic_sqrt_of_isSimplyConnected
-- status  : Proved
-- author  : @LG
-- created : 2026-12-04T21:17:17.44192+00:00
-- url     : https://prove2.me/theorems/218196f4-388f-5962-8ac1-05504fbff0e5
-- title:
--   Analytic branch of the square root on a simply connected domain
-- statement:
--   **Analytic branch of the square root on a simply connected domain.**
--
--   Let $U \subseteq \mathbb{C}$ be open and simply connected, and let $f$ be holomorphic on a neighborhood of every point of $U$ (i.e. `AnalyticOnNhd \u2102 f U`) with $f(z) \neq 0$ for all $z \in U$. Then there exists a holomorphic $g$ on a neighborhood of every point of $U$ with
--   $$g(z)^2 = f(z) \quad \text{for all } z \in U,$$
--   i.e. $U$ carries an *analytic* branch of the two-valued inverse of $w \mapsto w^2$ composed with $f$.
--
--   **Why this is a genuine Mathlib gap.** Mathlib's `Complex.exists_continuousOn_pow_eq` (in `Mathlib/Analysis/Complex/BranchLogRoot.lean`) produces a **continuous** branch of the $n$-th root of a nonvanishing continuous function on an open simply connected set. The classical result that the branch is *analytic* whenever $f$ is (Monodromy meets Riemann removable-singularity reasoning; equivalently $g' = f'/(2g)$) is not available. This problem supplies the case $n = 2$.
--
--   **Proof architecture** (fully machine-checked at submission):
--   1. Obtain the continuous branch $b$ with $b(z)^2 = f(z)$ from `Complex.exists_continuousOn_pow_eq`; nonvanishing of $f$ forces $b \neq 0$ on $U$.
--   2. Differentiate: along $\mathcal{N}[\neq]\,z_0$ one has
--   $$\mathrm{slope}(b) = \frac{\mathrm{slope}(f)}{b + b(z_0)} \longrightarrow \frac{f'(z_0)}{2\,b(z_0)},$$
--   using the eventual nonvanishing of $b + b(z_0)$ (triangle inequality against the ball of radius $\|b(z_0)\|$ around $2 b(z_0)$) and `hasDerivAt_iff_tendsto_slope`.
--   3. Convert to `DifferentiableOn` via `Complex.analyticOnNhd_iff_differentiableOn` and back to `AnalyticOnNhd` on the open set $U$.
--
--   **Use.** This is the square-root step of the inverse-branch construction in the quadratic family $z \mapsto z^2 + c$ (Mañé–Sad–Sullivan, *On the dynamics of rational maps*, Ann. Sci. ENS 16 (1983), Lemma III.1): at each level of the backward-orbit tree of a target point $a(c)$ one takes analytic branches of $w \mapsto \pm\sqrt{\varphi(c) - c}$.
-- source:
--   Mañé–Sad–Sullivan, On the dynamics of rational maps, Ann. Sci. ENS 16 (1983), Lemma III.1 (square-root step); analytic upgrade of Mathlib Complex.exists_continuousOn_pow_eq

import Mathlib

open Set Filter
open scoped Topology

namespace Mandelbrot

/-- On an open simply connected subset `U` of `ℂ`, a nonvanishing analytic function has an
analytic square-root branch: there is `g` analytic on `U` with `g z ^ 2 = f z` for all `z ∈ U`. -/
theorem exists_analytic_sqrt_of_isSimplyConnected {U : Set ℂ} (hUo : IsOpen U)
    (hUsc : IsSimplyConnected U) (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f U)
    (hf0 : ∀ z ∈ U, f z ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g U ∧ ∀ z ∈ U, g z ^ 2 = f z := by sorry

end Mandelbrot
