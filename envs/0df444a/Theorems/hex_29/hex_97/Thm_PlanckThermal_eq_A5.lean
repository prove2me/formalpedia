-- Prove2me | Theorems.hex_29.hex_97.Thm_PlanckThermal_eq_A5
-- name    : PlanckThermal.eq_A5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:11:42.633917+00:00
-- url     : https://prove2.me/theorems/2997c46c-e73a-5d69-856e-4645b3c603d8
-- title:
--   Eq. (A.5) — joint convexity of $D_B^2$ and $D_A^2$
-- statement:
--   For density matrices $\rho_1,\rho_2,\sigma_1,\sigma_2$ of the same finite dimension and $\lambda\in[0,1]$, both for $D=D_B$ and for $D=D_A$,
--
--   $$
--   D^2\big(\lambda\rho_1+(1-\lambda)\rho_2,\ \lambda\sigma_1+(1-\lambda)\sigma_2\big)\le\lambda D^2(\rho_1,\sigma_1)+(1-\lambda)D^2(\rho_2,\sigma_2).
--   $$
--
--   Joint convexity of $D_A^2$ is what allows time-averaged outputs in the Planckian bound (step (C.10)).
--
--   Differences from the source:
--   - encoding: fidelity $F(\rho,\sigma)=(\mathrm{Tr}\sqrt{\sqrt\sigma\rho\sqrt\sigma})^2$ (A.1) → the published `WildeQIT.fidelity` $\|\sqrt\rho\sqrt\sigma\|_1^2$; reason: the two expressions agree on positive semidefinite matrices, the only arguments used
-- source:
--   Abiuso, Rolandi, Calsamiglia, Sekatski, Perarnau-Llobet, An information-theoretic proof of the Planckian bound for thermalization, arXiv:2506.19188v1, Eq. (A.5), p. SM 1 (PDF p. 8)

import Mathlib
import Definitions.hex_fa.hex_e7.Def_PlanckThermal_Basic

open Matrix
open scoped ComplexOrder

namespace PlanckThermal

/-- **Eq. (A.5)** (p. SM 1). The squared Bures distance and the squared Bures angle are jointly
convex: for density matrices `ρ₁, ρ₂, σ₁, σ₂` and `λ ∈ [0, 1]`,
`D²(λρ₁ + (1−λ)ρ₂, λσ₁ + (1−λ)σ₂) ≤ λD²(ρ₁, σ₁) + (1−λ)D²(ρ₂, σ₂)` for `D = D_B` and `D = D_A`. -/
theorem eq_A5 {d : Type} [Fintype d] [DecidableEq d]
    (ρ₁ ρ₂ σ₁ σ₂ : Matrix d d ℂ) (hρ₁ : IsDensity ρ₁) (hρ₂ : IsDensity ρ₂)
    (hσ₁ : IsDensity σ₁) (hσ₂ : IsDensity σ₂) (lam : ℝ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    buresDist ((lam : ℂ) • ρ₁ + ((1 - lam : ℝ) : ℂ) • ρ₂) ((lam : ℂ) • σ₁ + ((1 - lam : ℝ) : ℂ) • σ₂) ^ 2
        ≤ lam * buresDist ρ₁ σ₁ ^ 2 + (1 - lam) * buresDist ρ₂ σ₂ ^ 2 ∧
    buresAngle ((lam : ℂ) • ρ₁ + ((1 - lam : ℝ) : ℂ) • ρ₂) ((lam : ℂ) • σ₁ + ((1 - lam : ℝ) : ℂ) • σ₂) ^ 2
        ≤ lam * buresAngle ρ₁ σ₁ ^ 2 + (1 - lam) * buresAngle ρ₂ σ₂ ^ 2 := by sorry

end PlanckThermal
