-- Prove2me | Theorems.hex_36.hex_d5.Thm_FiniteEnergyPlane_exists_blowup_points_within
-- name    : FiniteEnergyPlane.exists_blowup_points_within
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-03T13:36:35.542069+00:00
-- url     : https://prove2.me/theorems/36d506b7-28d5-5acb-b0fa-c7e7f62c5175
-- title:
--   Blow-up points with doubling control relative to closed sets
-- statement:
--   Let $F_k\subseteq\mathbb{C}$ be closed, $z_k\in F_k$, $\rho>0$, and let $g_k:\mathbb{C}\to[0,\infty)$ be continuous on $\overline B(z_k,\rho)\cap F_k$ with $g_k(z_k)>0$ and $g_k(z_k)\to\infty$. Then there are $\zeta_k\in F_k$ and $\varepsilon_k>0$ with
--   $$\varepsilon_k\to0,\quad \varepsilon_k\,g_k(\zeta_k)\to\infty,\quad |z_k-\zeta_k|\to0,\quad \overline B(\zeta_k,\varepsilon_k)\subseteq\overline B(z_k,\rho),$$
--   $$g_k\le 2\,g_k(\zeta_k)\quad\text{on }\overline B(\zeta_k,\varepsilon_k)\cap F_k .$$
--
--   Role: selecting points of almost maximal size with doubling control for functions on closed domains, such as half-disks, where discs around the chosen points need not lie inside the domain.
--
--   **Formalization Note** The positivity $g_k(\zeta_k)>0$ is part of the conclusion.
-- source:
--   Relative version of Hofer's topological lemma (H. Hofer, Invent. Math. 114 (1993), 515–563)

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Blow-up points relative to closed sets. Let `F k ⊆ ℂ` be closed, `z k ∈ F k`, `ρ > 0`, and let
`g k ≥ 0` be continuous on `closedBall (z k) ρ ∩ F k` with `g k (z k) > 0` and `g k (z k) → ∞`.
Then there are points `ζ k ∈ F k` and radii `ε k > 0` with `ε k → 0`, `ε k · g k (ζ k) → ∞`,
`‖z k - ζ k‖ → 0`, `closedBall (ζ k) (ε k) ⊆ closedBall (z k) ρ`, and
`g k ≤ 2 g k (ζ k)` on `closedBall (ζ k) (ε k) ∩ F k`. -/
theorem exists_blowup_points_within (g : ℕ → ℂ → ℝ) (F : ℕ → Set ℂ) (z : ℕ → ℂ) (ρ : ℝ)
    (hρ : 0 < ρ) (hF : ∀ k, IsClosed (F k)) (hz : ∀ k, z k ∈ F k)
    (hg : ∀ k, ContinuousOn (g k) (closedBall (z k) ρ ∩ F k))
    (hg0 : ∀ k w, 0 ≤ g k w) (hpos : ∀ k, 0 < g k (z k))
    (hblow : Tendsto (fun k => g k (z k)) atTop atTop) :
    ∃ ζ : ℕ → ℂ, ∃ ε : ℕ → ℝ, (∀ k, 0 < ε k) ∧ Tendsto ε atTop (𝓝 0) ∧
      Tendsto (fun k => ε k * g k (ζ k)) atTop atTop ∧
      Tendsto (fun k => ‖z k - ζ k‖) atTop (𝓝 0) ∧ (∀ k, 0 < g k (ζ k)) ∧ (∀ k, ζ k ∈ F k) ∧
      (∀ k, closedBall (ζ k) (ε k) ⊆ closedBall (z k) ρ) ∧
      ∀ k, ∀ y ∈ closedBall (ζ k) (ε k) ∩ F k, g k y ≤ 2 * g k (ζ k) := by
  sorry

end FiniteEnergyPlane
