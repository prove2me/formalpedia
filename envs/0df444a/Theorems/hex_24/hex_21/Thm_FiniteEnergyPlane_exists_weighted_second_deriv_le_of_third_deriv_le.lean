-- Prove2me | Theorems.hex_24.hex_21.Thm_FiniteEnergyPlane_exists_weighted_second_deriv_le_of_third_deriv_le
-- name    : FiniteEnergyPlane.exists_weighted_second_deriv_le_of_third_deriv_le
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-19T08:21:16.823483+00:00
-- url     : https://prove2.me/theorems/24215d44-e37d-57ba-9b7b-177645e611cb
-- title:
--   Interpolation of second derivatives on a punctured disk in the cylindrical metric
-- statement:
--   Let $\Gamma_0\subset\mathbb C$ be a finite set and $w(z)=\prod_{p\in\Gamma_0}|z-p|$ the cylindrical weight of the definition `FiniteEnergyPlane_GraphChart`. Write $D$ for the open unit disk and $\mu$ for the measure $w^{-2}\,dA$ on $D$. Let $\beta>0$ and $K\in\mathbb R$.
--
--   For every $\kappa'>0$ there is $\kappa>0$ such that every $C^3$ map $v:D\setminus\Gamma_0\to\mathbb C$ with
--   $$w\,\|Dv\|\le\kappa\,w^{\beta},\qquad w^3\|D^3v\|\le K\qquad\text{on }D\setminus\Gamma_0$$
--   satisfies
--   $$w^2\|D^2v\|\le\kappa'\,w^{\beta/2}\qquad\text{on }D\setminus\Gamma_0 .$$
--
--   Role: an interpolation inequality in the cylindrical metric $w^{-2}|dz|^2$, uniform up to the unit circle and up to the punctures. It turns decay of first derivatives and a bound on third derivatives into decay of second derivatives, for sections over punctured holomorphic disks.
--
--   **Formalization Note** $D^kv$ is `iteratedFDeriv ℝ k v`, $w$ is `cylWeight Γ₀`, and the powers $w^\beta$, $w^{\beta/2}$ are real powers. $\kappa$ depends only on $\Gamma_0,\beta,K,\kappa'$.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11 (cylindrical Sobolev spaces on the punctured disk)

import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff

/-- **Interpolation in the cylindrical metric.** Let `w = cylWeight Γ₀`, `β > 0` and `K ∈ ℝ`. For
every `κ' > 0` there is `κ > 0` such that every `C³` map `v` on the open unit disk minus `Γ₀` with
`w ‖Dv‖ ≤ κ w ^ β` and `w ^ 3 ‖D³v‖ ≤ K` satisfies `w ^ 2 ‖D²v‖ ≤ κ' w ^ (β / 2)` there. -/
theorem exists_weighted_second_deriv_le_of_third_deriv_le (Γ₀ : Finset ℂ) (β K : ℝ) (hβ : 0 < β)
    (κ' : ℝ) (hκ' : 0 < κ') :
    ∃ κ : ℝ, 0 < κ ∧ ∀ v : ℂ → ℂ, ContDiffOn ℝ 3 v (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) →
      (∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
        cylWeight Γ₀ z * ‖iteratedFDeriv ℝ 1 v z‖ ≤ κ * cylWeight Γ₀ z ^ β) →
      (∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), cylWeight Γ₀ z ^ 3 * ‖iteratedFDeriv ℝ 3 v z‖ ≤ K) →
      ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
        cylWeight Γ₀ z ^ 2 * ‖iteratedFDeriv ℝ 2 v z‖ ≤ κ' * cylWeight Γ₀ z ^ (β / 2) := by
  sorry

end FiniteEnergyPlane
