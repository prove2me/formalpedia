-- Prove2me | Theorems.hex_40.hex_57.Thm_FiniteEnergyPlane_exists_weighted_third_deriv_bound_of_close_puncturedDisk
-- name    : FiniteEnergyPlane.exists_weighted_third_deriv_bound_of_close_puncturedDisk
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-19T14:50:24.594123+00:00
-- url     : https://prove2.me/theorems/4057a3a3-6287-5ecf-ac63-357d161e0ced
-- title:
--   Uniform weighted derivative bounds up to order three for punctured holomorphic disks near a given one
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with contact planes $\xi$, and let $e$ embed the disk of radius $\rho>1$ into $S$ so that, on $B_\rho$, the characteristic field vanishes only at $z_0$, which is positive and nicely elliptic. Let $\Lambda$ be a real normed space, $\delta>0$ and $p\mapsto J_p$ a family of complex structures on $\xi$, $d\lambda_0$-compatible for $\|p\|<\delta$, with $(p,y)\mapsto J_p(y)$ of class $C^\infty$. A *disk* $(p,\Gamma,u)$ is a finite set $\Gamma$ in the open unit disk $D$ and a finite-energy $\tilde J_p$-holomorphic map $u$ on $\bar D\setminus\Gamma$, smooth up to the boundary, whose boundary loop lies in $e(B_\rho)$ and winds once around $e(z_0)$ (`IsDiskCurve`).
--
--   Fix a disk $(p_0,\Gamma_0,u_0)$, $\|p_0\|<\delta$, whose punctures are negative, nondegenerate ends over periodic Reeb orbits, and a number $r_1<1$. Let $w(z)=\prod_{q\in\Gamma_0}|z-q|$ (`cylWeight Γ₀`).
--
--   There are $\kappa_0>0$ and $K$ with the following property. Let $(p,\Gamma,u)$ be a disk with $\|p\|<\delta$ and $\|p-p_0\|<\kappa_0$, and let $\psi:\mathbb C\to\mathbb C$ be a smooth bijection with $\psi(\Gamma_0)=\Gamma$, $\psi(z)=z$ for $|z|\ge r_1$ and $\|D^k(\psi-\mathrm{id})\|\le\kappa_0$ for $k\le3$. Suppose that on $D\setminus\Gamma_0$
--   $$\|u\circ\psi-u_0\|\le\kappa_0\|u_0\|,\qquad w\,\|D(u\circ\psi)-Du_0\|\le\kappa_0\|u_0\|,$$
--   and that the boundary loops of $u$ and $u_0$ in the parameter disk $B_\rho$ are uniformly $\kappa_0$-close. Then on $D\setminus\Gamma_0$
--   $$w^k\,\|D^k(u\circ\psi)\|\le K\,\|u_0\|\qquad(k\le3).$$
--
--   Role: one of the estimates relating the punctured disks near a given one to sections over it, in the setting of Theorem 1.15 of Hofer–Wysocki–Zehnder (1999).
--
--   **Formalization Note** $K$ depends on neither $u$, $\psi$ nor $p$. The loops are given by `HasDiskBoundary e z₀ (ball 0 ρ)`, that is $u(e^{2\pi it})=e(c(t))$ with $c(t)\in B_\rho$. The ends are `IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1)` for some `ReebOrbit` `Q`. $D^k$ is `iteratedFDeriv ℝ k`.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11 (proof of Theorem 1.15)

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.hex_6f.hex_ea.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal Real

/-- Uniform weighted bounds for derivatives up to order three. Let `(p₀, Γ₀, u₀)` be a punctured
`J̃`-holomorphic disk with negative nondegenerate ends, with boundary on an embedded disk `e(B_ρ)` with one nicely
elliptic point, and `w = cylWeight Γ₀`. There are `κ₀ > 0` and `K` such that for every disk `(p, Γ, u)`
with `‖p - p₀‖ < κ₀` and every diffeomorphism `ψ` of the plane, `κ₀`-close to the identity in `C³`, the identity on
`r₁ ≤ |z|`, with `ψ(Γ₀) = Γ`: if `‖u ∘ ψ - u₀‖` and `w ‖D(u ∘ ψ) - Du₀‖` are at most `κ₀ ‖u₀‖` on the punctured open disk
and the boundary loops in the parameter disk are `κ₀`-close, then `w ^ k ‖D^k(u ∘ ψ)‖ ≤ K ‖u₀‖` there for `k ≤ 3`. -/
theorem exists_weighted_third_deriv_bound_of_close_puncturedDisk (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2))
    (p₀ : Λ) (hp₀ : ‖p₀‖ < δ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1)
    (hu₀ : IsDiskCurve H (J p₀) e z₀ (ball 0 ρ) Γ₀ u₀)
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1))
    (r₁ : ℝ) (hr₁ : r₁ < 1) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∃ K : ℝ, ∀ p : Λ, ‖p‖ < δ → ‖p - p₀‖ < κ₀ →
      ∀ (Γ : Finset ℂ) (u : ℂ → V 1) (ψ : ℂ → ℂ),
        IsDiskCurve H (J p) e z₀ (ball 0 ρ) Γ u →
        ContDiff ℝ ∞ ψ → Function.Bijective ψ → ψ '' (Γ₀ : Set ℂ) = Γ →
        (∀ z : ℂ, r₁ ≤ ‖z‖ → ψ z = z) →
        (∀ k ≤ 3, ∀ z : ℂ, ‖iteratedFDeriv ℝ k (fun x => ψ x - x) z‖ ≤ κ₀) →
        (∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ‖u (ψ z) - u₀ z‖ ≤ κ₀ * ‖u₀ z‖ ∧
          cylWeight Γ₀ z * ‖fderiv ℝ (fun x => u (ψ x)) z - fderiv ℝ u₀ z‖ ≤ κ₀ * ‖u₀ z‖) →
        (∃ c c₀ : ℝ → ℂ, HasDiskBoundary e z₀ (ball 0 ρ) u c ∧
          HasDiskBoundary e z₀ (ball 0 ρ) u₀ c₀ ∧ ∀ t, dist (c t) (c₀ t) < κ₀) →
        ∀ k ≤ 3, ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
          cylWeight Γ₀ z ^ k * ‖iteratedFDeriv ℝ k (fun x => u (ψ x)) z‖ ≤ K * ‖u₀ z‖ := by
  sorry

end FiniteEnergyPlane
