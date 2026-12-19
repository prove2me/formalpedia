-- Prove2me | Theorems.hex_09.hex_52.Thm_FiniteEnergyPlane_exists_bound_iteratedFDeriv_jtilde_family
-- name    : FiniteEnergyPlane.exists_bound_iteratedFDeriv_jtilde_family
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-19T16:28:44.287952+00:00
-- url     : https://prove2.me/theorems/0952db91-260c-5c75-b14c-1193fec1474d
-- title:
--   Uniform interior derivative bounds for a smooth family of symplectization structures
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb R^{2n+2}$ be strictly star-shaped and let $J_p$ be a family of complex structures on $\xi$, depending smoothly on $p$ in a normed space and compatible for $|p|<\delta$. Let $|p_0|<\delta$, let $K_0\subset\mathbb R^{2n+2}\setminus\{0\}$ be compact, $C\in\mathbb R$ and $m\in\mathbb N$.
--
--   There are $\kappa>0$ and $M$ with the following property. Let $|p|<\delta$, $|p-p_0|<\kappa$, and let $v$ be a $C^1$ map from the open unit disk to $K_0$ which is $\tilde J_p$-holomorphic with $\|Dv\|\le C$. Then $\|D^kv(0)\|\le M$ for all $k\le m$.
--
--   Role: interior elliptic estimate, uniform in the parameter. Used for `FiniteEnergyPlane.exists_weighted_third_deriv_bound_of_close_puncturedDisk`.
--
--   **Formalization Note** $\tilde J_p$ is `Jtilde H (J p)`. The parameter space may be infinite-dimensional.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11 (proof of Theorem 1.15)

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff Real

/-- Interior derivative bounds that are uniform in a smooth family of structures. Let `J p` be a smooth family of compatible complex structures
on `ξ`, `‖p₀‖ < δ`, `K₀ ⊆ V n \ {0}` compact, `C` a constant and `m ∈ ℕ`. There are `κ > 0` and `M` such that every `C¹` map `v` of the open unit disk
into `K₀` that is `J̃_p`-holomorphic for some `p` with `‖p - p₀‖ < κ` and satisfies `‖Dv‖ ≤ C` has `‖Dᵏ v(0)‖ ≤ M` for `k ≤ m`. -/
theorem exists_bound_iteratedFDeriv_jtilde_family {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    (J : Λ → V n → V n →L[ℝ] V n) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V n => J q.1 q.2)) (p₀ : Λ) (hp₀ : ‖p₀‖ < δ)
    (K₀ : Set (V n)) (hK₀ : IsCompact K₀) (hK₀0 : (0 : V n) ∉ K₀) (C : ℝ) (m : ℕ) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ M : ℝ, ∀ p : Λ, ‖p‖ < δ → ‖p - p₀‖ < κ → ∀ v : ℂ → V n,
      ContDiffOn ℝ 1 v (ball 0 1) → JHolomorphic.IsJHolomorphicOn (Jtilde H (J p)) (ball 0 1) v →
      MapsTo v (ball 0 1) K₀ → (∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ v z‖ ≤ C) →
      ∀ k ≤ m, ‖iteratedFDeriv ℝ k v 0‖ ≤ M := by
  sorry

end FiniteEnergyPlane
