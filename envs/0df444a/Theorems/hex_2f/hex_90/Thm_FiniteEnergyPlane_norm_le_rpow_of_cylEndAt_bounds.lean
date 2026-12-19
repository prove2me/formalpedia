-- Prove2me | Theorems.hex_2f.hex_90.Thm_FiniteEnergyPlane_norm_le_rpow_of_cylEndAt_bounds
-- name    : FiniteEnergyPlane.norm_le_rpow_of_cylEndAt_bounds
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-18T20:49:59.034254+00:00
-- url     : https://prove2.me/theorems/2f90c7da-ffd1-5cc9-93b8-b87c8abe17aa
-- title:
--   From exponential decay in cylindrical coordinates to power bounds at a puncture
-- statement:
--   Let $E,F$ be real normed spaces, $\Theta:E\to\mathcal L(E,F)$, $u:\mathbb C\to E$, $z\in\mathbb C$, $r>0$. Suppose $u$ is differentiable on $B(z,r)\setminus\{z\}$ and so is
--   $$\pi(\zeta)=\Theta(u(\zeta))\,\big(Du(\zeta)\,1\big).$$
--   Let $c(s,t)=z+e^{-2\pi(s+it)}$ (the cylindrical coordinates `cylEndAt z`), $U=u\circ c$, and for $v\in\{(1,0),(0,1)\}$ put $\Xi_v(q)=\Theta(U(q))\,(DU(q)\,v)$. Let $N:\mathbb C\to\mathbb R$ and $b,C,S\in\mathbb R$, and assume that for all $s\ge S$, $t\in\mathbb R$ and both $v$: $\Xi_v$ is differentiable at $(s,t)$ and
--   $$\|\Xi_v(s,t)\|\le C\,N(c(s,t))\,e^{-bs},\qquad \|D\Xi_v(s,t)\|\le C\,N(c(s,t))\,e^{-bs}.$$
--   Then there are $\delta>0$ and $K$ such that for $0<|\zeta-z|<\delta$:
--   $$\|\pi(\zeta)\|\le K\,N(\zeta)\,|\zeta-z|^{\frac{b}{2\pi}-1},\qquad \|D\pi(\zeta)\|\le K\,N(\zeta)\,|\zeta-z|^{\frac{b}{2\pi}-2}.$$
--
--   Role: converts exponential decay of a first-order expression in cylindrical coordinates at a puncture into power-law bounds in the disk coordinate, for the expression and its derivative.
--
--   **Formalization Note** Derivatives are `fderiv ℝ`; $\mathbb R^2$ carries the sup norm; powers are `Real.rpow`. $N$ is arbitrary (no sign assumption).
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11 (auxiliary statement)

import Definitions.hex_10.hex_9f.Def_FiniteEnergyPlane_Winding
import Mathlib

namespace FiniteEnergyPlane

open Set Metric Filter Topology
open scoped ContDiff Real

/-- Transfer of bounds from cylindrical coordinates `ζ = z + e^{-2π(s+it)}` to the punctured disk.
Let `Θ : E → (E →L F)` and `u : ℂ → E` be differentiable on `B(z, r) \ {z}`, with
`π(ζ) = Θ(u ζ)(∂ₛu(ζ))` differentiable there. Let `U(s, t) = u(cylEndAt z s t)` and, for
`v ∈ {(1, 0), (0, 1)}`, `Ξ_v(q) = Θ(U q)(DU(q) v)`. If for `s ≥ S` each `Ξ_v` is differentiable and
`‖Ξ_v(s, t)‖, ‖DΞ_v(s, t)‖ ≤ C N(ζ) e^{-bs}` with `ζ = cylEndAt z s t`, then for some `δ > 0` and
`K`, at `0 < |ζ - z| < δ`: `‖π(ζ)‖ ≤ K N(ζ) |ζ - z|^(b/(2π) - 1)` and
`‖Dπ(ζ)‖ ≤ K N(ζ) |ζ - z|^(b/(2π) - 2)`. -/
theorem norm_le_rpow_of_cylEndAt_bounds {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : ℂ → E) (Θ : E → E →L[ℝ] F) (z : ℂ) (r : ℝ) (hr : 0 < r)
    (hu : ∀ ζ ∈ ball z r \ {z}, DifferentiableAt ℝ u ζ)
    (hπ : ∀ ζ ∈ ball z r \ {z},
      DifferentiableAt ℝ (fun ζ' => Θ (u ζ') (fderiv ℝ u ζ' 1)) ζ)
    (N : ℂ → ℝ) (b C S : ℝ)
    (hcyl : ∀ v ∈ ({((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ))} : Set (ℝ × ℝ)), ∀ s ≥ S, ∀ t : ℝ,
      DifferentiableAt ℝ (fun q : ℝ × ℝ => Θ (u (cylEndAt z q.1 q.2))
        (fderiv ℝ (fun q' : ℝ × ℝ => u (cylEndAt z q'.1 q'.2)) q v)) (s, t) ∧
      ‖Θ (u (cylEndAt z s t))
        (fderiv ℝ (fun q' : ℝ × ℝ => u (cylEndAt z q'.1 q'.2)) (s, t) v)‖ ≤
          C * N (cylEndAt z s t) * Real.exp (-(b * s)) ∧
      ‖fderiv ℝ (fun q : ℝ × ℝ => Θ (u (cylEndAt z q.1 q.2))
        (fderiv ℝ (fun q' : ℝ × ℝ => u (cylEndAt z q'.1 q'.2)) q v)) (s, t)‖ ≤
          C * N (cylEndAt z s t) * Real.exp (-(b * s))) :
    ∃ δ > (0 : ℝ), ∃ K : ℝ, ∀ ζ : ℂ, 0 < ‖ζ - z‖ → ‖ζ - z‖ < δ →
      ‖Θ (u ζ) (fderiv ℝ u ζ 1)‖ ≤ K * N ζ * ‖ζ - z‖ ^ (b / (2 * π) - 1) ∧
      ‖fderiv ℝ (fun ζ' => Θ (u ζ') (fderiv ℝ u ζ' 1)) ζ‖ ≤
        K * N ζ * ‖ζ - z‖ ^ (b / (2 * π) - 2) := by
  sorry

end FiniteEnergyPlane
