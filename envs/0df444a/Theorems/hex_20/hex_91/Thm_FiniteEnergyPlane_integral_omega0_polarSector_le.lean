-- Prove2me | Theorems.hex_20.hex_91.Thm_FiniteEnergyPlane_integral_omega0_polarSector_le
-- name    : FiniteEnergyPlane.integral_omega0_polarSector_le
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-11T10:37:42.190244+00:00
-- url     : https://prove2.me/theorems/20912585-e750-5a50-91e3-3abd21c3ef20
-- title:
--   The symplectic area of a map over a polar sector of the unit disk is bounded by the action of its outer arc plus a boundary term
-- statement:
--   Let $W:\mathbb{C}\to\mathbb{R}^{2n+2}$ be of class $C^2$ on the closed unit disk $D$ (derivatives at boundary points taken within $D$). Write $\omega_0$ for the standard symplectic form and $\lambda_0=\tfrac12\,\omega_0(x,\cdot)$ for the Liouville form on $\mathbb{R}^{2n+2}$. Let $0<r_1<1$ and $\theta_1<\theta_2\le\theta_1+1$, and let
--   $$A=\{\rho e^{2\pi i\theta}\;:\;r_1<\rho<1,\ \theta_1<\theta<\theta_2\}$$
--   be the polar sector of $D$ that touches the unit circle along the arc $\{e^{2\pi i\theta}:\theta_1\le\theta\le\theta_2\}$. Let $\sigma$ be the rest of the boundary of $A$: the inner arc $\{r_1e^{2\pi i\theta}:\theta_1\le\theta\le\theta_2\}$ and the two radial sides $\{\rho e^{2\pi i\theta_j}:r_1\le\rho\le1\}$, $j=1,2$. Suppose $|W|\le B$ and $\|DW\|\le M$ on $\sigma$, where $|\cdot|$ is the sup norm on $\mathbb{R}^{2n+2}$.
--
--   Then $\omega_0(\partial_s W,\partial_t W)$ is integrable on $A$ and
--   $$\int_A \omega_0(\partial_s W,\partial_t W)\,ds\,dt\le\int_{\theta_1}^{\theta_2}\lambda_0\big(\tfrac{d}{d\theta}W(e^{2\pi i\theta})\big)d\theta+(2n+2)\,B\,M\,\big(2\pi(\theta_2-\theta_1)+2(1-r_1)\big).$$
--
--   So the symplectic area of $W$ over a thin sector at the unit circle is controlled by the action of $W$ along the arc of the unit circle plus a term proportional to the length of the rest of the boundary and to the size of $W$ and $DW$ there. It is used to bound the $d\lambda$-energy that a pseudoholomorphic disk carries near a boundary point.
--
--   **Formalization Note.** `V n` carries the sup norm. The bounds are `‖W z‖ ≤ B` and `‖fderivWithin ℝ W (closedBall 0 1) z‖ ≤ M` for `z` in the union of the images of `Icc θ₁ θ₂` under `θ ↦ ccwLoop r₁ θ` and of `Icc r₁ 1` under `ρ ↦ ccwLoop ρ θⱼ`.
-- source:
--   Toward H. Hofer, K. Wysocki, E. Zehnder, A characterisation of the tight three-sphere, Duke Math. J. 81 (1995), 159–226, proof of Theorem 2.1 (pp. 179–181)

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Set
open scoped ContDiff Real

/-- The `ω₀`-integral of a map over a polar sector touching the unit circle, bounded by the action of its
outer arc and the size of the map on the rest of the boundary. Let `W : ℂ → V n` be `C²` on the closed
unit disk, `0 < r₁ < 1` and `θ₁ < θ₂ ≤ θ₁ + 1`. Suppose `‖W‖ ≤ B` and `‖DW‖ ≤ M` (derivative within the
closed disk) on the inner arc `{r₁ e^{2πiθ} : θ₁ ≤ θ ≤ θ₂}` and on the two radial sides
`{ρ e^{2πiθⱼ} : r₁ ≤ ρ ≤ 1}`. Then the integral of `ω₀(∂ₛW, ∂ₜW)` over the open sector
`{ρ e^{2πiθ} : r₁ < ρ < 1, θ₁ < θ < θ₂}` is at most the action `∫_{θ₁}^{θ₂} W*λ₀` of the outer arc plus
`(2n + 2) B M (2π(θ₂ - θ₁) + 2(1 - r₁))` (and the integrand is integrable on the sector). -/
theorem integral_omega0_polarSector_le {n : ℕ} (W : ℂ → V n)
    (hW : ContDiffOn ℝ 2 W (closedBall 0 1)) (r₁ θ₁ θ₂ B M : ℝ) (hr₁ : 0 < r₁) (hr₁₁ : r₁ < 1)
    (hθ : θ₁ < θ₂) (hθ₁ : θ₂ ≤ θ₁ + 1)
    (hB : ∀ z ∈ (fun θ => ccwLoop r₁ θ) '' Icc θ₁ θ₂ ∪ (fun ρ => ccwLoop ρ θ₁) '' Icc r₁ 1 ∪
      (fun ρ => ccwLoop ρ θ₂) '' Icc r₁ 1, ‖W z‖ ≤ B)
    (hM : ∀ z ∈ (fun θ => ccwLoop r₁ θ) '' Icc θ₁ θ₂ ∪ (fun ρ => ccwLoop ρ θ₁) '' Icc r₁ 1 ∪
      (fun ρ => ccwLoop ρ θ₂) '' Icc r₁ 1, ‖fderivWithin ℝ W (closedBall 0 1) z‖ ≤ M) :
    IntegrableOn (fun z => omega0 (ds W z) (dt W z))
        ((fun p : ℝ × ℝ => ccwLoop p.1 p.2) '' (Ioo r₁ 1 ×ˢ Ioo θ₁ θ₂)) ∧
    ∫ z in (fun p : ℝ × ℝ => ccwLoop p.1 p.2) '' (Ioo r₁ 1 ×ˢ Ioo θ₁ θ₂),
        omega0 (ds W z) (dt W z) ≤
      (∫ θ in θ₁..θ₂, liouville (W (ccwLoop 1 θ)) (deriv (fun t => W (ccwLoop 1 t)) θ)) +
        (2 * n + 2) * B * M * (2 * π * (θ₂ - θ₁) + 2 * (1 - r₁)) := by
  sorry

end FiniteEnergyPlane
