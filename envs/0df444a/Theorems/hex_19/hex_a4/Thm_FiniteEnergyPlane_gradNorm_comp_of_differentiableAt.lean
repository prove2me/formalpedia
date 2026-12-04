-- Prove2me | Theorems.hex_19.hex_a4.Thm_FiniteEnergyPlane_gradNorm_comp_of_differentiableAt
-- name    : FiniteEnergyPlane.gradNorm_comp_of_differentiableAt
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-03T13:36:33.498262+00:00
-- url     : https://prove2.me/theorems/19a4a629-25a6-572e-86c8-9d41880794cf
-- title:
--   The ℝ-invariant gradient norm under a holomorphic change of variables
-- statement:
--   Let $u:\mathbb{C}\to\mathbb{R}^{2n+2}$ and let $f:\mathbb{C}\to\mathbb{C}$ be complex differentiable at $w$. Assume $a\circ u$ and $\operatorname{pr}\circ u$ are differentiable at $f(w)$. Then
--   $$|\nabla(u\circ f)(w)| = |f'(w)|\,|\nabla u(f(w))| .$$
--   Here $|\nabla u(z)|=\|D(a\circ u)(z)\|+\|D(\operatorname{pr}\circ u)(z)\|$, where $a$ is the $\mathbb{R}$-coordinate of the symplectization and $\operatorname{pr}$ the radial projection onto $S$.
--
--   Role: reading gradient bounds of pseudoholomorphic curves in another holomorphic coordinate, e.g. after a Möbius transformation of the disk.
--
--   **Formalization Note** $|\nabla u|$ is `gradNorm H u`, defined with `fderiv`; $a$ is `aCoord H` and $\operatorname{pr}$ is `proj H`. No hypothesis on $H$ is needed.
-- source:
--   Standard (chain rule); used toward H. Hofer, Invent. Math. 114 (1993), Section 3.3

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- The `ℝ`-invariant gradient norm under a holomorphic change of variables. If `f : ℂ → ℂ` is
complex differentiable at `w` and `aCoord H ∘ u`, `proj H ∘ u` are differentiable at `f w`, then
`|∇(u ∘ f)(w)| = |f'(w)| · |∇u(f w)|`, where `|∇·|` is `gradNorm H`. -/
theorem gradNorm_comp_of_differentiableAt {n : ℕ} (H : V n → ℝ) (u : ℂ → V n) (f : ℂ → ℂ)
    (w : ℂ) (hf : DifferentiableAt ℂ f w)
    (ha : DifferentiableAt ℝ (fun y => aCoord H (u y)) (f w))
    (hp : DifferentiableAt ℝ (fun y => proj H (u y)) (f w)) :
    gradNorm H (fun z => u (f z)) w = ‖deriv f w‖ * gradNorm H u (f w) := by
  sorry

end FiniteEnergyPlane
