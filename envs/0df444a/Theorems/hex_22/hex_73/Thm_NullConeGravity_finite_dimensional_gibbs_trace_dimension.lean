-- Prove2me | Theorems.hex_22.hex_73.Thm_NullConeGravity_finite_dimensional_gibbs_trace_dimension
-- name    : NullConeGravity.finite_dimensional_gibbs_trace_dimension
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-27T19:11:15.584898+00:00
-- url     : https://prove2.me/theorems/2273b454-63f9-44eb-ac9a-7a187d64d52f
-- title:
--   Recovering dimension from the normalized area Gibbs state (Eq. 5.39c, finite-dimensional case)
-- statement:
--   Let $H$ be a nonzero finite-dimensional complex Hilbert space, and let $s$ be a self-adjoint operator on $H$. In §5.2, $s=\widehat{\mathscr A}/(4G_N\hbar)$ is the dimensionless area restricted to the clock window. Define $Z=\operatorname{Tr}_H(e^{-s})$ and $\rho=Z^{-1}e^{-s}$ as in Eqs. (5.39a–b). Then $Z$ is real and strictly positive, and
--   $$\dim_{\mathbb C} H=Z\,\operatorname{Tr}_H(\rho e^s).$$
--   This proves the trace identity in Eq. (5.39c) once finite dimensionality has been established. In the gravitational application, proving that the physical clock projection has finite-dimensional range is a separate open step.
-- source:
--   Venkatesa Chandrasekaran, An algebraic quantization of gravity from the null cone, arXiv:2611.34924v1, p. 43, §5.2, Eqs. (5.39a–c), dimensionless area as in Eq. (5.24). https://arxiv.org/html/2611.34924v1#S5.E39.3

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open NormedSpace
open scoped InnerProductSpace

theorem NullConeGravity.finite_dimensional_gibbs_trace_dimension {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H] [FiniteDimensional ℂ H]
    (s : H →L[ℂ] H) (hs : IsSelfAdjoint s) :
    let Z := LinearMap.trace ℂ H (exp (-s)).toLinearMap
    let ρ := Z⁻¹ • exp (-s)
    0 < Z.re ∧ Z.im = 0 ∧
      (Module.finrank ℂ H : ℂ) = Z * LinearMap.trace ℂ H (ρ * exp s).toLinearMap := by sorry
