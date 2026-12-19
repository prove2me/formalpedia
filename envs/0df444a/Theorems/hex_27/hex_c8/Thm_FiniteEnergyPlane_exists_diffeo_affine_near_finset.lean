-- Prove2me | Theorems.hex_27.hex_c8.Thm_FiniteEnergyPlane_exists_diffeo_affine_near_finset
-- name    : FiniteEnergyPlane.exists_diffeo_affine_near_finset
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-19T16:03:13.049639+00:00
-- url     : https://prove2.me/theorems/27c8d621-d9e8-5015-874f-7b9caa6a873d
-- title:
--   Diffeomorphisms close to the identity with prescribed affine behaviour near finitely many points
-- statement:
--   Let $\Gamma_0\subset\mathbb C$ be finite, $r>0$, and suppose that different points of $\Gamma_0$ have distance at least $4r$. For every $\kappa>0$ there is $\mu>0$ with the following property. Let $z,L:\mathbb C\to\mathbb C$ satisfy $|z(w)-w|\le\mu$ and $|L(w)-1|\le\mu$ for $w\in\Gamma_0$. Then there is a smooth bijection $\psi:\mathbb C\to\mathbb C$ such that
--
--   - $\psi(x)=z(w)+L(w)(x-w)$ for $w\in\Gamma_0$ and $|x-w|\le\frac54r$;
--   - $\psi(x)=x$ if $|x-w|\ge\frac74r$ for all $w\in\Gamma_0$;
--   - $\|D^k(\psi-\mathrm{id})(x)\|\le\kappa$ for $k\le3$ and all $x$.
--
--   Role: moves the punctures of a nearby punctured disk to those of a fixed one. Used for `FiniteEnergyPlane.exists_diffeo_close_of_isExpC1Close_puncturedDisk`.
--
--   **Formalization Note** $D^k$ is `iteratedFDeriv ℝ k`. Only the values of $z$ and $L$ on $\Gamma_0$ matter.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11 (proof of Theorem 1.15)

import Mathlib

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff Real

/-- Diffeomorphisms of the plane close to the identity with prescribed affine behaviour near finitely many points. Let
`Γ₀ ⊆ ℂ` be finite with mutual distances at least `4r > 0`. For every `κ > 0` there is `μ > 0` such that whenever `‖z w - w‖ ≤ μ` and
`‖L w - 1‖ ≤ μ` for `w ∈ Γ₀`, there is a smooth bijection `ψ` of `ℂ` with `ψ x = z w + L w (x - w)` for `‖x - w‖ ≤ 5r/4`, `w ∈ Γ₀`, with
`ψ x = x` at distance at least `7r/4` from `Γ₀`, and with all derivatives of `ψ - id` of order at most `3` bounded by `κ`. -/
theorem exists_diffeo_affine_near_finset (Γ₀ : Finset ℂ) (r : ℝ) (hr : 0 < r)
    (hsep : ∀ w ∈ Γ₀, ∀ w' ∈ Γ₀, w ≠ w' → 4 * r ≤ dist w w') (κ : ℝ) (hκ : 0 < κ) :
    ∃ μ > 0, ∀ z L : ℂ → ℂ, (∀ w ∈ Γ₀, ‖z w - w‖ ≤ μ ∧ ‖L w - 1‖ ≤ μ) →
      ∃ ψ : ℂ → ℂ, ContDiff ℝ ∞ ψ ∧ Function.Bijective ψ ∧
        (∀ w ∈ Γ₀, ∀ x, ‖x - w‖ ≤ 5 * r / 4 → ψ x = z w + L w * (x - w)) ∧
        (∀ x, (∀ w ∈ Γ₀, 7 * r / 4 ≤ ‖x - w‖) → ψ x = x) ∧
        ∀ k ≤ 3, ∀ x, ‖iteratedFDeriv ℝ k (fun x => ψ x - x) x‖ ≤ κ := by
  sorry

end FiniteEnergyPlane
