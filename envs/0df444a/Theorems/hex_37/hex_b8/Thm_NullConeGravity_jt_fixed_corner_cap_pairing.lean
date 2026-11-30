-- Prove2me | Theorems.hex_37.hex_b8.Thm_NullConeGravity_jt_fixed_corner_cap_pairing
-- name    : NullConeGravity.jt_fixed_corner_cap_pairing
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T03:44:32.07588+00:00
-- url     : https://prove2.me/theorems/37b8a2c8-1403-453f-aae1-2e8506a6203c
-- title:
--   JT §2.13–2.14 — Fixed-corner cap pairing with a resolved matter basis
-- statement:
--   On the clock interval $(0,\ell]$ let $h$ be a continuous compactly supported profile of unit $L^2$ mass, and let $\xi$ be a unit matter state. Resolve the matter overlap through any Hilbert basis. The sum over matter labels, with the same clock coordinate at both ends of the cut, converges to $\delta_{mn}$ for the clock phase states of Eq. (2.14). The states are orthonormal and have identical clock probabilities. Here the regulated contributions are the stipulated diagonal matter-resolution terms, with basis coefficients of $\xi$ and the clock overlap in the Lebesgue measure.
-- source:
--   Chandrasekaran, arXiv:2611.34924v1, Eqs. (2.13a–c), (2.14a–c), Fig. 5a. https://arxiv.org/html/2611.34924v1#S2.E13.2

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.l2Space

open MeasureTheory Set Complex AddCircle
open scoped Interval ComplexConjugate InnerProductSpace

theorem NullConeGravity.jt_fixed_corner_cap_pairing {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (b : HilbertBasis ι ℂ H) (ℓ : ℝ) (hℓ : 0 < ℓ) (h : ℝ → ℂ)
    (hh : Continuous h) (compact : HasCompactSupport h)
    (normalization : (∫ u in (0 : ℝ)..ℓ, ‖h u‖ ^ 2) = 1)
    (ξ : H) (hξ : ‖ξ‖ = 1) :
    let μ : Measure ℝ := volume.restrict (Ioc 0 ℓ)
    let F := fun u => ∫ v in (0 : ℝ)..u, ‖h v‖ ^ 2
    let phase := fun (n : ℤ) (u : ℝ) => h u * fourier n (F u : AddCircle (1 : ℝ))
    ∃ ψ : ℤ → Lp H 2 μ,
      Orthonormal ℂ ψ ∧
      (∀ n, ∀ᵐ u ∂μ, ψ n u = phase n u • ξ) ∧
      (∀ n (s : Set ℝ), (∫ u in s, ‖ψ n u‖ ^ 2 ∂μ) = ∫ u in s, ‖h u‖ ^ 2 ∂μ) ∧
      (∀ m n, HasSum
        (fun j => (⟪ξ, b j⟫_ℂ * ⟪b j, ξ⟫_ℂ) *
          (∫ u in (0 : ℝ)..ℓ, conj (phase m u) * phase n u))
        (if m = n then (1 : ℂ) else 0)) ∧
      ¬ FiniteDimensional ℂ (Lp H 2 μ) := by sorry
