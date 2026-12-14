-- Prove2me | Theorems.hex_2f.hex_a5.Thm_PauliPureTomo_fact_9
-- name    : PauliPureTomo.fact_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:07:53.063356+00:00
-- url     : https://prove2.me/theorems/2fa54f81-a24b-5c1a-be18-42a0766c7f3a
-- title:
--   Fact 9 — $f(\theta)=\inf_\gamma\Delta(\theta,\gamma)$ is unimodal, 2-Lipschitz and 16-regularized on $[0,\pi/2]$
-- statement:
--   With $|\hat\psi_{x0}\rangle,|\hat\psi_{x1}\rangle,|\psi_x\rangle$ and $\Delta$ as in Fact 8, the function
--   $$f(\theta):=\inf_{\gamma\in[0,2\pi]}\Delta(\theta,\gamma)$$
--   is unimodal (valley-shaped) on $[0,\pi/2]$, $2$-Lipschitz on $[0,\pi/2]$, and $16$-regularized on $[0,\pi/2]$.
--
--   Differences from the source:
--   - generalization: the estimates and conditional state of a node of the tree → arbitrary unit vectors $\hat\psi_{x0},\hat\psi_{x1}$, $\psi_x$; reason: the node objects are such vectors
--   - reading: “unimodal on $[0,\pi/2]$” → valley-shaped on $[0,\pi/2]$ (`IsValleyOn`); reason: Fact 9 feeds Claim 7, whose proof needs a minimizer-preserving (valley) shape; by (8) $f$ decreases then increases around $\theta^\star$
--   - encoding: $f$ defined for $\theta\in[0,\pi/2]$ → $f$ defined for all real $\theta$; Lipschitz and regularization stated on $[0,\pi/2]$; reason: values outside the domain are never used
-- source:
--   Grewal, Gupta, He, Sen, Singhal, Nearly Time-Optimal Pure State Tomography with Pauli Measurements, arXiv:2601.04444v2, Fact 9, p. 10 (proof p. 29)

import Mathlib
import Definitions.hex_ef.hex_ea.Def_PauliPureTomo_Delta
import Definitions.hex_20.hex_90.Def_PauliPureTomo_IsRegularizedOn

set_option autoImplicit false
open scoped BigOperators ComplexConjugate Matrix ComplexOrder ENNReal
open MeasureTheory ProbabilityTheory
noncomputable section

namespace PauliPureTomo
open LindbladTolerant.Testing

/-- Fact 9, arXiv:2601.04444v2, p. 10: `f(θ) = inf_{γ ∈ [0,2π]} ∆(θ,γ)` is unimodal
(valley-shaped) on `[0, π/2]`, 2-Lipschitz and 16-regularized there. -/
theorem fact_9 {m : ℕ} (φ₀ φ₁ : Vec m) (hφ₀ : IsUnitVec φ₀) (hφ₁ : IsUnitVec φ₁)
    (ψ : Vec (m + 1)) (hψ : IsUnitVec ψ) :
    IsValleyOn (fInf φ₀ φ₁ ψ) (Set.Icc 0 (Real.pi / 2)) ∧
    LipschitzOnWith 2 (fInf φ₀ φ₁ ψ) (Set.Icc 0 (Real.pi / 2)) ∧
    IsRegularizedOn 16 (fInf φ₀ φ₁ ψ) (Set.Icc 0 (Real.pi / 2)) := by sorry

end PauliPureTomo
