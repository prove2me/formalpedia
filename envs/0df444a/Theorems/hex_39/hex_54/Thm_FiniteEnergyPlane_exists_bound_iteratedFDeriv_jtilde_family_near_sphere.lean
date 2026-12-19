-- Prove2me | Theorems.hex_39.hex_54.Thm_FiniteEnergyPlane_exists_bound_iteratedFDeriv_jtilde_family_near_sphere
-- name    : FiniteEnergyPlane.exists_bound_iteratedFDeriv_jtilde_family_near_sphere
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-19T16:32:11.065072+00:00
-- url     : https://prove2.me/theorems/3954f4fd-c221-56a5-8597-263fa5e3dae3
-- title:
--   Uniform derivative bounds near the boundary circle for a smooth family of symplectization structures
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb R^4$ be strictly star-shaped, and let $J_p$ be a family of complex structures on $\xi$, depending smoothly on $p$ in a normed space and compatible for $|p|<\delta$. Let $|p_0|<\delta$. Let $e$ embed the disk $B_\rho$, $\rho>1$, into $S$, and let $K\subset B_\rho$ be compact without zeros of the characteristic field of $e$. Let $r_2<1$, $C\in\mathbb R$ and $m\in\mathbb N$.
--
--   There are $\kappa>0$, $r_3<1$ and $M$ with the following property. Let $|p|<\delta$, $|p-p_0|<\kappa$. Let $u$ be smooth on $\{r_2<|z|\le1\}$, $\tilde J_p$-holomorphic with $\|Du\|\le C$ on $\{r_2<|z|<1\}$, and $u(z)\in e(K)$ for $|z|=1$. Then $\|D^ku(z)\|\le M$ for all $k\le m$ and $r_3\le|z|<1$.
--
--   Role: boundary elliptic estimate, uniform in the parameter. Used for `FiniteEnergyPlane.exists_weighted_third_deriv_bound_of_close_puncturedDisk`.
--
--   **Formalization Note** $\tilde J_p$ is `Jtilde H (J p)`, and the characteristic field of $e$ is `charField e`.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11 (proof of Theorem 1.15)

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff Real

/-- Derivative bounds near the boundary circle that are uniform in a smooth family of structures. Let `e` embed the disk of radius `ρ > 1` into `S`,
`K ⊆ B_ρ` compact without zeros of the characteristic field of `e`, `J p` a smooth family of compatible complex structures on `ξ`, `‖p₀‖ < δ`,
`r₂ < 1`, `C` a constant and `m ∈ ℕ`. There are `κ > 0`, `r₃ < 1` and `M` such that: if `u` is smooth on `r₂ < |z| ≤ 1`, `J̃_p`-holomorphic with `‖Du‖ ≤ C` on
`r₂ < |z| < 1` for some `p` with `‖p - p₀‖ < κ`, and maps the unit circle into `e(K)`, then `‖Dᵏ u(z)‖ ≤ M` for `k ≤ m` and `r₃ ≤ |z| < 1`. -/
theorem exists_bound_iteratedFDeriv_jtilde_family_near_sphere (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2)) (p₀ : Λ) (hp₀ : ‖p₀‖ < δ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hKc : ∀ z ∈ K, charField e z ≠ 0)
    (r₂ : ℝ) (hr₂ : r₂ < 1) (C : ℝ) (m : ℕ) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ r₃ < (1 : ℝ), ∃ M : ℝ, ∀ p : Λ, ‖p‖ < δ → ‖p - p₀‖ < κ → ∀ u : ℂ → V 1,
      ContDiffOn ℝ ∞ u {z | r₂ < ‖z‖ ∧ ‖z‖ ≤ 1} →
      JHolomorphic.IsJHolomorphicOn (Jtilde H (J p)) {z | r₂ < ‖z‖ ∧ ‖z‖ < 1} u →
      (∀ z ∈ sphere (0 : ℂ) 1, u z ∈ e '' K) →
      (∀ z : ℂ, r₂ < ‖z‖ → ‖z‖ < 1 → ‖fderiv ℝ u z‖ ≤ C) →
      ∀ k ≤ m, ∀ z : ℂ, r₃ ≤ ‖z‖ → ‖z‖ < 1 → ‖iteratedFDeriv ℝ k u z‖ ≤ M := by
  sorry

end FiniteEnergyPlane
