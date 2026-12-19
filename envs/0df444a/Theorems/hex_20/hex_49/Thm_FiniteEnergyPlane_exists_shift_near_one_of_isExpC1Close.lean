-- Prove2me | Theorems.hex_20.hex_49.Thm_FiniteEnergyPlane_exists_shift_near_one_of_isExpC1Close
-- name    : FiniteEnergyPlane.exists_shift_near_one_of_isExpC1Close
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-19T15:45:35.648065+00:00
-- url     : https://prove2.me/theorems/20494bd2-75c1-5139-ad62-2e93cb087e8e
-- title:
--   Closeness of punctured disks on the ends with planar shifts near 1
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb R^4$ be strictly star-shaped, $J_p$ a family of compatible complex structures on $\xi$ for $\|p\|<\delta$, and let $(p_0,\Gamma_0,u_0)$ be an embedded finite-energy punctured $\tilde J_{p_0}$-holomorphic disk with boundary on an embedded disk $e(B_\rho)\subset S$, whose ends are negative and nondegenerate. Write $[y]=(a(y),x(y))\in\mathbb R\times S$ for the symplectization coordinates of $y=e^{2a}x$.
--
--   There is $r_0>0$, and for all $0<r\le r_0$, $\alpha>0$, $\mu>0$ there is $\varepsilon>0$, such that for every such disk $(p,\Gamma,u)$, $\|p\|<\delta$, that is $\varepsilon$-close to $(\Gamma_0,u_0)$ in the sense of `IsExpC1Close` with parameters $r,\alpha$, there is a bijection $\sigma:\Gamma\to\Gamma_0$ with:
--
--   - $|z-\sigma(z)|<\mu$ for $z\in\Gamma$;
--   - $[u]$ and $[u_0]$ and their first derivatives are $\mu$-close at every point of the closed unit disk at distance at least $r$ from $\Gamma\cup\Gamma_0$;
--   - for every $z\in\Gamma$ there is $l\in\mathbb C$ with $|l-1|<\mu$ such that for $0<|\zeta|<2r$
--   $$\big|[u(z+\zeta)]-[u_0(\sigma(z)+l\zeta)]\big|\le\mu|\zeta|^{\alpha/2\pi},\qquad|\zeta|\,\big\|D_\zeta[u(z+\zeta)]-D_\zeta[u_0(\sigma(z)+l\zeta)]\big\|\le\mu|\zeta|^{\alpha/2\pi}.$$
--
--   Role: the shifts of the cylindrical coordinates in the definition of exponential closeness are unrestricted; this controls them. Used for `FiniteEnergyPlane.exists_diffeo_close_of_isExpC1Close_puncturedDisk`.
--
--   **Formalization Note** $[y]$ is `symplCoord H y`. A shift $(s,t)\mapsto(s+c_1,t+c_2)$ of the coordinates $\zeta=e^{-2\pi(s+it)}$ is multiplication by $l=e^{-2\pi(c_1+ic_2)}$. $r_0$ does not depend on $\alpha$ or $\mu$.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11 (proof of Theorem 1.15)

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.hex_6f.hex_ea.Def_FiniteEnergyPlane_ExpC1Close

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff Real

/-- Hofer–Wysocki–Zehnder (1999), *Properties III*, § 11: closeness of punctured disks on their ends in planar coordinates.
Let `(p₀, Γ₀, u₀)` be an embedded punctured `J̃`-holomorphic disk with negative nondegenerate ends. There is `r₀ > 0`, and for
`0 < r ≤ r₀`, `α > 0`, `μ > 0` an `ε > 0`, such that for every disk `(p, Γ, u)` with `IsExpC1Close H r α ε Γ u Γ₀ u₀` there is a
bijection `σ : Γ ≃ Γ₀` moving each puncture by less than `μ` for which the symplectization coordinates of `u` and `u₀` and their
first derivatives are `μ`-close at distance at least `r` from `Γ ∪ Γ₀`, and at every `z ∈ Γ` there is `l ∈ ℂ` with `‖l - 1‖ < μ`
such that for `0 < ‖ζ‖ < 2r` the symplectization coordinates of `u (z + ζ)` and `u₀ (σ z + l ζ)` differ by at most
`μ ‖ζ‖ ^ (α / 2π)`, and `‖ζ‖` times the difference of their derivatives in `ζ` is at most `μ ‖ζ‖ ^ (α / 2π)`. -/
theorem exists_shift_near_one_of_isExpC1Close (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (z₀ : ℂ)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (p₀ : Λ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1)
    (hu₀ : IsDiskCurve H (J p₀) e z₀ (ball 0 ρ) Γ₀ u₀) (hemb₀ : IsEmbeddedOnDisk Γ₀ u₀)
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1)) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ α : ℝ, 0 < α → ∀ μ : ℝ, 0 < μ →
      ∃ ε : ℝ, 0 < ε ∧ ∀ p : Λ, ‖p‖ < δ → ∀ (Γ : Finset ℂ) (u : ℂ → V 1),
        IsDiskCurve H (J p) e z₀ (ball 0 ρ) Γ u → IsExpC1Close H r α ε Γ u Γ₀ u₀ →
        ∃ σ : Γ ≃ Γ₀, (∀ z : Γ, dist (z : ℂ) (σ z : ℂ) < μ) ∧
          (∀ z ∈ closedBall (0 : ℂ) 1, (∀ w ∈ Γ ∪ Γ₀, r ≤ dist z w) →
            dist (symplCoord H (u z)) (symplCoord H (u₀ z)) < μ ∧
              ‖fderivWithin ℝ (fun y => symplCoord H (u y)) (closedBall 0 1) z -
                  fderivWithin ℝ (fun y => symplCoord H (u₀ y)) (closedBall 0 1) z‖ < μ) ∧
          ∀ z : Γ, ∃ l : ℂ, ‖l - 1‖ < μ ∧ ∀ ζ : ℂ, ζ ≠ 0 → ‖ζ‖ < 2 * r →
            dist (symplCoord H (u (z + ζ))) (symplCoord H (u₀ (σ z + l * ζ))) ≤
              μ * ‖ζ‖ ^ (α / (2 * π)) ∧
            ‖ζ‖ * ‖fderiv ℝ (fun x => symplCoord H (u (z + x))) ζ -
              fderiv ℝ (fun x => symplCoord H (u₀ (σ z + l * x))) ζ‖ ≤
              μ * ‖ζ‖ ^ (α / (2 * π)) := by
  sorry

end FiniteEnergyPlane
