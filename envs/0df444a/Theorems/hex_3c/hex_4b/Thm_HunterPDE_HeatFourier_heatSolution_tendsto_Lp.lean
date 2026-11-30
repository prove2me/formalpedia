-- Prove2me | Theorems.hex_3c.hex_4b.Thm_HunterPDE_HeatFourier_heatSolution_tendsto_Lp
-- name    : HunterPDE.HeatFourier.heatSolution_tendsto_Lp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T10:58:33.576504+00:00
-- url     : https://prove2.me/theorems/3c4b10e4-b3bf-4ecc-8b86-40c1f2b03b60
-- title:
--   Theorem 5.5 (last part) — $u(\cdot,t)\to f$ in $L^p$ as $t\to0^+$ for $f\in L^p$, $1\le p<\infty$
-- statement:
--   Let $1 \le p < \infty$ and $f \in L^p(\mathbb{R}^n)$ be real-valued, and let
--   $$u(x,t) = \int_{\mathbb{R}^n} \Gamma(x-y,t)\, f(y)\,dy, \qquad \Gamma(x,t) = \frac{1}{(4\pi t)^{n/2}}\, e^{-|x|^2/4t},$$
--   be the heat convolution (5.5)–(5.6). Then
--   $$\|u(\cdot,t) - f\|_{L^p(\mathbb{R}^n)} \longrightarrow 0 \qquad \text{as } t \to 0^+ .$$
--
--   This is the last assertion of Theorem 5.5: the initial condition of the heat equation is attained in the $L^p$ sense for rough data. Equivalently, the Gaussian family $\{\Gamma(\cdot,t)\}_{t>0}$ is an approximate identity on $L^p(\mathbb{R}^n)$ for $p < \infty$; unlike the compactly supported mollifiers of the book's Theorem 1.28, the kernels have full support, so the statement needs the Gaussian tail estimate. The statement is false for $p = \infty$ (take $f$ the indicator of a half-space).
--
--   **Formalization Note** The $L^p$ norm is `eLpNorm` with values in $[0,\infty]$; $u$ is `heatSolution n f`, a Bochner integral; the limit is along the filter $t \to 0^+$ (`𝓝[>] 0`).
-- source:
--   J. K. Hunter, Notes on Partial Differential Equations, UC Davis lecture notes (revised 6/18/2014), Chapter 5, Theorem 5.5, p. 131 (last assertion: u(·,t) → f in L^p as t → 0+ for p < ∞), https://www.math.ucdavis.edu/~hunter/pdes/pde_notes.pdf

import Mathlib
import Definitions.hex_d2.hex_1c.Def_HunterPDE_HeatFourier_HeatKernel

namespace HunterPDE.HeatFourier

open MeasureTheory Filter Topology
open scoped ENNReal

/-- Hunter, *Notes on PDEs*, p. 131, Theorem 5.5 (last assertion): the heat kernel is an
approximate identity in `Lᵖ`. If `1 ≤ p < ∞` and `f ∈ Lᵖ(ℝⁿ)`, then the heat convolution
`u(x, t) = ∫ Γ(x − y, t) f(y) dy` of (5.5) satisfies `u(·, t) → f` in `Lᵖ` as `t → 0⁺`. -/
theorem heatSolution_tendsto_Lp (n : ℕ) (p : ℝ≥0∞) (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : MemLp f p volume) :
    Tendsto (fun t : ℝ => eLpNorm (fun x => heatSolution n f x t - f x) p volume)
      (𝓝[>] 0) (𝓝 0) := by sorry

end HunterPDE.HeatFourier
