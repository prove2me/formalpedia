-- Prove2me | Theorems.hex_41.hex_95.Thm_FiniteEnergyPlane_tendsto_comp_of_tendstoCInftyLocOn
-- name    : FiniteEnergyPlane.tendsto_comp_of_tendstoCInftyLocOn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-08T06:32:13.117515+00:00
-- url     : https://prove2.me/theorems/41957730-9f2f-5d78-bfd3-5d8830d1743d
-- title:
--   $C^\infty_{loc}$ convergence gives convergence of values and derivatives along convergent sequences
-- statement:
--   Let $X$ be a proper real normed space (for example $\mathbb{C}$ or $\mathbb{R}^n$), $Y$ a real normed space, $O\subseteq X$ open, and $f_k\to g$ in $C^\infty_{loc}(O)$, with $g$ of class $C^1$ on $O$. If $x_k\to x_0\in O$, then
--
--   $$f_k(x_k)\to g(x_0)\quad\text{and}\quad Df_k(x_k)\to Dg(x_0).$$
--
--   **Formalization Note** $C^\infty_{loc}$ convergence is `JHolomorphic.TendstoCInftyLocOn f g O`: uniform convergence of every iterated derivative on every compact subset of $O$. Only orders $0$ and $1$ are used.
-- source:
--   Standard; used in U. Hryniewicz, Trans. Amer. Math. Soc. 364 (2012), arXiv:0812.4076, proof of Lemma 7.3 (3)

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open Filter Topology

/-- If `f k → g` in `C^∞_loc` on an open set `O`, `g` is `C¹` on `O`, and `xₖ → x₀ ∈ O`, then
`f k (xₖ) → g(x₀)` and `D(f k)(xₖ) → Dg(x₀)`. -/
theorem tendsto_comp_of_tendstoCInftyLocOn {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [ProperSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : ℕ → X → Y} {g : X → Y} {O : Set X} (hO : IsOpen O)
    (hc : JHolomorphic.TendstoCInftyLocOn f g O) (hg : ContDiffOn ℝ 1 g O)
    {x : ℕ → X} {x₀ : X} (hx₀ : x₀ ∈ O) (hx : Tendsto x atTop (𝓝 x₀)) :
    Tendsto (fun k => f k (x k)) atTop (𝓝 (g x₀)) ∧
      Tendsto (fun k => fderiv ℝ (f k) (x k)) atTop (𝓝 (fderiv ℝ g x₀)) := by
  sorry

end FiniteEnergyPlane
