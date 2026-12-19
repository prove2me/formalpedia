-- Prove2me | Theorems.hex_37.hex_1c.Thm_FiniteEnergyPlane_differentiableAt_graphDbarPoint
-- name    : FiniteEnergyPlane.differentiableAt_graphDbarPoint
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-18T20:57:53.700846+00:00
-- url     : https://prove2.me/theorems/371c5417-83a8-5def-96d7-183ed910040f
-- title:
--   Differentiability of the graph fibre defect at a point
-- statement:
--   For a chart $\Phi:\mathbb{C}\times\mathbb{C}\to\mathbb{R}^4$ and a field $\tilde J$ of endomorphisms of $\mathbb{R}^4$, the fibre defect $G_{\Phi,\tilde J}(z,b,P)\in\mathbb{C}$ (`graphDbarPoint`, definition `FiniteEnergyPlane_GraphChart`) of the graph with value $b$ and derivative $P$ at $z$ is $y_2-P(y_1)$, where $y=D\Phi(z,b)^{-1}\tilde J(\Phi(z,b))\,D\Phi(z,b)(1,P1)$.
--
--   Let $(z,b)\in\mathbb{C}^2$ and $P$ a real linear map $\mathbb{C}\to\mathbb{C}$. If $\Phi$ is of class $C^2$ on a neighbourhood of $(z,b)$, $D\Phi(z,b)$ is invertible and $\tilde J$ is differentiable at $\Phi(z,b)$, then $G_{\Phi,\tilde J}$ is differentiable at $(z,b,P)$.
--
--   Role: a pointwise regularity statement for the graph defect that needs only a $C^2$ chart near one point (compare the smoothness statement `FiniteEnergyPlane.contDiffOn_graphDbarPoint` for charts smooth on an open set). Used for the estimates on the zero section of graph charts in the proof of Theorem 1.15 of Hofer–Wysocki–Zehnder (1999).
--
--   **Formalization Note**: $P$ is `P : ℂ [×1]→L[ℝ] ℂ`; "$C^2$ near $(z,b)$" is `ContDiffAt ℝ 2 Φ (z, b)`; invertibility is `(fderiv ℝ Φ (z, b)).IsInvertible`.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11 (proof of Theorem 1.15)

import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

/-- The graph fibre defect is differentiable at `(z, b, P)` whenever the chart `Φ` is `C²` near
`(z, b)` with invertible derivative there and the field `Jt` is differentiable at `Φ (z, b)`. -/
theorem differentiableAt_graphDbarPoint (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1)
    (z b : ℂ) (P : ℂ [×1]→L[ℝ] ℂ) (hΦ : ContDiffAt ℝ 2 Φ (z, b))
    (hD : (fderiv ℝ Φ (z, b)).IsInvertible) (hJt : DifferentiableAt ℝ Jt (Φ (z, b))) :
    DifferentiableAt ℝ (graphDbarPoint Φ Jt) (z, b, P) := by
  sorry

end FiniteEnergyPlane
