-- Prove2me | Theorems.hex_1b.hex_7d.Thm_FiniteEnergyPlane_cylWeight_bounds_near_puncture
-- name    : FiniteEnergyPlane.cylWeight_bounds_near_puncture
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-18T19:44:55.653514+00:00
-- url     : https://prove2.me/theorems/1b7def0c-8117-5d77-8aea-018bb1ccdb00
-- title:
--   The puncture weight near a puncture
-- statement:
--   Let $\Gamma_0\subset\mathbb{C}$ be finite, $w(z)=\prod_{z_j\in\Gamma_0}|z-z_j|$, and $z_j\in\Gamma_0$. Then there are $\varepsilon>0$ and $K>0$ such that for every $z$ with $0<|z-z_j|<\varepsilon$:
--   - $z\notin\Gamma_0$;
--   - $K^{-1}|z-z_j|\le w(z)\le K|z-z_j|$;
--   - $\|Dw(z)\|\le K$.
--
--   Role: near each puncture the weight is comparable to the distance to that puncture and is Lipschitz; used for the estimates near the punctures in the proof of Theorem 1.15 of Hofer–Wysocki–Zehnder (1999).
--
--   **Formalization Note**: $w$ is `cylWeight Γ₀` and $Dw$ is `fderiv ℝ (cylWeight Γ₀)` (as a real-linear map $\mathbb{C}\to\mathbb{R}$).
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11 (proof of Theorem 1.15)

import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

open Metric

/-- Near a puncture `w₀ ∈ Γ₀` the weight `cylWeight Γ₀` is comparable to `‖z - w₀‖` and has bounded
derivative, and no other puncture is close. -/
theorem cylWeight_bounds_near_puncture (Γ₀ : Finset ℂ) (w₀ : ℂ) (hw₀ : w₀ ∈ Γ₀) :
    ∃ ε > 0, ∃ K > 0, ∀ z : ℂ, 0 < ‖z - w₀‖ → ‖z - w₀‖ < ε →
      z ∉ (Γ₀ : Set ℂ) ∧ K⁻¹ * ‖z - w₀‖ ≤ cylWeight Γ₀ z ∧ cylWeight Γ₀ z ≤ K * ‖z - w₀‖ ∧
        ‖fderiv ℝ (cylWeight Γ₀) z‖ ≤ K := by
  sorry

end FiniteEnergyPlane
