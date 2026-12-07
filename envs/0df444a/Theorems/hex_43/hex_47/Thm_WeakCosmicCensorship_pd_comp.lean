-- Prove2me | Theorems.hex_43.hex_47.Thm_WeakCosmicCensorship_pd_comp
-- name    : WeakCosmicCensorship.pd_comp
-- status  : Proved
-- author  : @BishopWolf
-- created : 2026-12-06T12:53:10.940716+00:00
-- url     : https://prove2.me/theorems/4347d122-3201-597c-8969-2ee0776b3f94
-- title:
--   The chain rule for the chart derivative
-- statement:
--   For a differentiable scalar field $\varphi$ on $\mathbb{R}^4$ and a differentiable map $F:\mathbb{R}^4\to\mathbb{R}^4$, the chart derivative of $\varphi\circ F$ in the $a$-th direction is the ambient gradient of $\varphi$ at $F(x)$ contracted with the $a$-th column of the Jacobian:
--   $$\partial_a(\varphi\circ F)(x)=\sum_{A=0}^{3}\partial_A\varphi(F(x))\,J^A{}_a(x).$$
--   This is the four-dimensional Fréchet chain rule written in coordinates.  It is the base of the composition law for Jacobians and of the pullback of the ambient metric along a development isometry.
-- source:
--   Standard Fréchet chain rule; Y. Choquet-Bruhat and R. Geroch, Comm. Math. Phys. 14 (1969), 329–335.

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
open Set StrongCosmicCensorship

namespace WeakCosmicCensorship
theorem pd_comp (a : Fin 4) (φ : Coords → ℝ) (F : Coords → Coords) (x : Coords)
    (hφ : DifferentiableAt ℝ φ (F x)) (hF : DifferentiableAt ℝ F x) :
    pd a (fun y => φ (F y)) x = ∑ A : Fin 4, pd A φ (F x) * jac F x A a := by sorry
end WeakCosmicCensorship
