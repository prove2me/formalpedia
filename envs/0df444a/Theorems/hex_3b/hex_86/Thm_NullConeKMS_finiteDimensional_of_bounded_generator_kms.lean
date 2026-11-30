-- Prove2me | Theorems.hex_3b.hex_86.Thm_NullConeKMS_finiteDimensional_of_bounded_generator_kms
-- name    : NullConeKMS.finiteDimensional_of_bounded_generator_kms
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T00:42:43.968008+00:00
-- url     : https://prove2.me/theorems/3b86725a-e418-45ed-8d48-bef5a907181c
-- title:
--   Finite dimension from a bounded-generator KMS state on B(H)
-- statement:
--   Let $H$ be a complex Hilbert space and $K$ a bounded self-adjoint operator. If a normalized positive complex-linear functional on the full bounded-operator algebra satisfies the exponential KMS boundary identity for every pair of operators at a real inverse temperature, then $H$ is finite-dimensional. The identity on the full algebra is an explicit hypothesis.
-- source:
--   Robert Sherwood, On closed gluing and finite-dimensionality in null-cone quantum gravity, §4.1, https://doi.org/10.5281/zenodo.24572346. This formalization uses the all-operator bounded-generator identity. The existence of such a state for the gravitational cap is a separate question.

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
open NormedSpace

theorem NullConeKMS.finiteDimensional_of_bounded_generator_kms
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (K : (H →L[ℂ] H)) (selfAdjoint : IsSelfAdjoint K)
    (β : ℝ) (ω : (H →L[ℂ] H) →ₗ[ℂ] ℂ) (normalized : ω 1 = 1)
    (positive : ∀ a, 0 ≤ (ω (star a * a)).re)
    (kms : ∀ a b, ω (a * b) = ω (b * exp (-(β • K)) * a * exp (β • K))) :
    FiniteDimensional ℂ H := by sorry
