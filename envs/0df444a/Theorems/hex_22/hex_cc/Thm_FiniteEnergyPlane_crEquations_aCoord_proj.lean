-- Prove2me | Theorems.hex_22.hex_cc.Thm_FiniteEnergyPlane_crEquations_aCoord_proj
-- name    : FiniteEnergyPlane.crEquations_aCoord_proj
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-19T08:00:48.995281+00:00
-- url     : https://prove2.me/theorems/22cc0a26-a583-52de-bf86-df9de54ff870
-- title:
--   Cauchy–Riemann equations of a curve in symplectization coordinates
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb R^{2n+2}$ be strictly star-shaped with Reeb field $R$, and $J$ a compatible complex structure on $\xi$. Let $U:\mathbb C\to\mathbb R^{2n+2}$ be real differentiable at $z$ with $U(z)\ne0$ and $\partial_sU+\tilde J(U)\,\partial_tU=0$ at $z$. Write $a$ and $w$ for the $\mathbb R$- and $S$-coordinates of $U$, $\lambda$ for the Liouville form and $\pi v=v-\lambda_w(v)R(w)$. Then at $z$
--   $$\partial_sa=\lambda_w(\partial_tw),\qquad \partial_ta=-\lambda_w(\partial_sw),\qquad \pi\,\partial_sw+J(w)\,\pi\,\partial_tw=0.$$
--
--   **Role.** Pointwise form of the equations, at an arbitrary point of the domain and without an energy hypothesis, so that it can be used in any holomorphic coordinate.
--
--   **Formalization note.** $\pi$ is `piXi`; `ds`, `dt` are the partial derivatives along $1$ and $i$.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectisations III: Fredholm theory (1999), Section 11; H. Hofer, K. Wysocki, E. Zehnder, Finite energy cylinders of small area, Ergodic Theory Dynam. Systems 22 (2002)

import Definitions.hex_10.hex_9f.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff Real

/-- The Cauchy–Riemann equations in the coordinates `a = aCoord ∘ U`, `w = proj ∘ U`. If `U` is
differentiable at `z`, `U z ≠ 0` and `∂ₛU + J̃(U) ∂ₜU = 0` at `z`, then `∂ₛa = λ_w(∂ₜw)`, `∂ₜa = -λ_w(∂ₛw)` and
`π ∂ₛw + J(w) π ∂ₜw = 0` at `z`, where `π v = v - λ_w(v) R(w)`. -/
theorem crEquations_aCoord_proj {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (U : ℂ → V n) (z : ℂ)
    (hd : DifferentiableAt ℝ U z) (hz : U z ≠ 0)
    (hU : JHolomorphic.dbarJ (Jtilde H J) U z = 0) :
    ds (fun y => aCoord H (U y)) z =
        liouville (proj H (U z)) (dt (fun y => proj H (U y)) z) ∧
      dt (fun y => aCoord H (U y)) z =
        -liouville (proj H (U z)) (ds (fun y => proj H (U y)) z) ∧
      piXi H (proj H (U z)) (ds (fun y => proj H (U y)) z) +
        J (proj H (U z)) (piXi H (proj H (U z)) (dt (fun y => proj H (U y)) z)) = 0 := by
  sorry

end FiniteEnergyPlane
