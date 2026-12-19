-- Prove2me | Theorems.hex_2d.hex_66.Thm_FiniteEnergyPlane_exists_diffeo_close_of_isExpC1Close_puncturedDisk
-- name    : FiniteEnergyPlane.exists_diffeo_close_of_isExpC1Close_puncturedDisk
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-19T14:49:30.834654+00:00
-- url     : https://prove2.me/theorems/2d664e77-a0d2-5d64-b95f-ca34dbd5e65f
-- title:
--   Reparametrization of exponentially C¹-close punctured holomorphic disks with weighted C¹ closeness
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with contact planes $\xi$, let $e:\mathbb C\to\mathbb R^4$ be a map, $\rho$ a real number and $z_0\in\mathbb C$. Let $\Lambda$ be a real normed space, $\delta>0$ and $p\mapsto J_p$ a family of complex structures on $\xi$, $d\lambda_0$-compatible for $\|p\|<\delta$. A *disk* $(p,\Gamma,u)$ is a finite set $\Gamma$ in the open unit disk $D$ and a finite-energy $\tilde J_p$-holomorphic map $u$ on $\bar D\setminus\Gamma$, smooth up to the boundary, whose boundary loop lies in $e(B_\rho)$ and winds once around $e(z_0)$ (`IsDiskCurve`).
--
--   Fix a disk $(p_0,\Gamma_0,u_0)$, $\|p_0\|<\delta$, that is an embedding of $\bar D\setminus\Gamma_0$ and whose punctures are negative, nondegenerate ends over periodic Reeb orbits. Let $w(z)=\prod_{q\in\Gamma_0}|z-q|$ (`cylWeight Γ₀`).
--
--   There is $r_1<1$ such that for every $\alpha>0$ there are $r_0>0$ and $\beta>0$, and for all $0<r\le r_0$ and $\kappa>0$ there is $\varepsilon>0$, with the following property. Let $(p,\Gamma,u)$ be a disk, $\|p\|<\delta$, that is $\varepsilon$-close to $(\Gamma_0,u_0)$ in $C^1$ with exponential rate $\alpha$ on the ends of radius $2r$ (definition `FiniteEnergyPlane_ExpC1Close`). Then there is a smooth bijection $\psi:\mathbb C\to\mathbb C$ with $\psi(\Gamma_0)=\Gamma$, $\psi(z)=z$ for $|z|\ge r_1$, $\|D^k(\psi-\mathrm{id})\|\le\kappa$ for $k\le3$, and on $D\setminus\Gamma_0$
--   $$\|u\circ\psi-u_0\|\le\kappa\,w^\beta\|u_0\|,\qquad w\,\|D(u\circ\psi)-Du_0\|\le\kappa\,w^\beta\|u_0\| .$$
--
--   Role: one of the estimates relating the punctured disks near a given one to sections over it, in the setting of Theorem 1.15 of Hofer–Wysocki–Zehnder (1999).
--
--   **Formalization Note** The closeness is `IsExpC1Close H r α ε Γ u Γ₀ u₀`, where the shifts of the cylindrical coordinates are not bounded by assumption. The ends are `IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1)` for some `ReebOrbit` `Q`. $D^k$ is `iteratedFDeriv ℝ k`, $w^\beta$ is a real power, and norms are those of $\mathbb R^4$, in which $\|u_0\|$ tends to $0$ at the punctures.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11 (proof of Theorem 1.15)

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.hex_6f.hex_ea.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal Real

/-- Reparametrization of punctured disks close to a given one. Let `(p₀, Γ₀, u₀)` be an embedded punctured
`J̃`-holomorphic disk with negative nondegenerate ends and `w = cylWeight Γ₀`. There is `r₁ < 1`, for every
`α > 0` there are `r₀ > 0` and `β > 0`, and for `0 < r ≤ r₀` and `κ > 0` an `ε > 0`, such that for every disk
`(p, Γ, u)` with `IsExpC1Close H r α ε Γ u Γ₀ u₀` some diffeomorphism `ψ` of the plane takes `Γ₀` to `Γ`, is the
identity on `r₁ ≤ |z|`, is `κ`-close to the identity in `C³`, and on the open unit disk minus `Γ₀` satisfies
`‖u ∘ ψ - u₀‖ ≤ κ w ^ β ‖u₀‖` and `w ‖D(u ∘ ψ) - Du₀‖ ≤ κ w ^ β ‖u₀‖`. -/
theorem exists_diffeo_close_of_isExpC1Close_puncturedDisk (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (z₀ : ℂ)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (p₀ : Λ) (hp₀ : ‖p₀‖ < δ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1)
    (hu₀ : IsDiskCurve H (J p₀) e z₀ (ball 0 ρ) Γ₀ u₀) (hemb₀ : IsEmbeddedOnDisk Γ₀ u₀)
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1)) :
    ∃ r₁ < (1 : ℝ), ∀ α : ℝ, 0 < α → ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ β : ℝ, 0 < β ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ κ : ℝ, 0 < κ → ∃ ε : ℝ, 0 < ε ∧ ∀ p : Λ, ‖p‖ < δ → ∀ (Γ : Finset ℂ) (u : ℂ → V 1),
        IsDiskCurve H (J p) e z₀ (ball 0 ρ) Γ u →
        IsExpC1Close H r α ε Γ u Γ₀ u₀ →
        ∃ ψ : ℂ → ℂ, ContDiff ℝ ∞ ψ ∧ Function.Bijective ψ ∧ ψ '' (Γ₀ : Set ℂ) = Γ ∧
          (∀ z : ℂ, r₁ ≤ ‖z‖ → ψ z = z) ∧
          (∀ k ≤ 3, ∀ z : ℂ, ‖iteratedFDeriv ℝ k (fun x => ψ x - x) z‖ ≤ κ) ∧
          ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
            ‖u (ψ z) - u₀ z‖ ≤ κ * cylWeight Γ₀ z ^ β * ‖u₀ z‖ ∧
            cylWeight Γ₀ z * ‖fderiv ℝ (fun x => u (ψ x)) z - fderiv ℝ u₀ z‖ ≤
              κ * cylWeight Γ₀ z ^ β * ‖u₀ z‖ := by
  sorry

end FiniteEnergyPlane
