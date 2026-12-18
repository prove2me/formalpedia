-- Prove2me | Theorems.hex_41.hex_4c.Thm_PlanckThermal_eq_A4
-- name    : PlanckThermal.eq_A4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:11:28.260164+00:00
-- url     : https://prove2.me/theorems/414c163f-bcd0-511c-9a51-3e60eca603ab
-- title:
--   Eq. (A.4) — the Bures angle and the Bures distance are metrics on density matrices
-- statement:
--   For density matrices $\rho,\sigma,\kappa$ of any finite dimension, each of $D=D_A$ (Bures angle) and $D=D_B$ (Bures distance) is a distance: $D(\rho,\sigma)=D(\sigma,\rho)\ge0$, $D(\rho,\sigma)=0$ exactly when $\rho=\sigma$, and
--
--   $$
--   D(\rho,\sigma)+D(\sigma,\kappa)\ge D(\rho,\kappa).
--   $$
--
--   The triangle inequality for $D_A$ is the first step (C.9) of the Planckian bound.
--
--   Differences from the source:
--   - encoding: fidelity $F(\rho,\sigma)=(\mathrm{Tr}\sqrt{\sqrt\sigma\rho\sqrt\sigma})^2$ (A.1) → the published `WildeQIT.fidelity` $\|\sqrt\rho\sqrt\sigma\|_1^2$; reason: the two expressions agree on positive semidefinite matrices, the only arguments used
-- source:
--   Abiuso, Rolandi, Calsamiglia, Sekatski, Perarnau-Llobet, An information-theoretic proof of the Planckian bound for thermalization, arXiv:2506.19188v1, Eq. (A.4), p. SM 1 (PDF p. 8)

import Mathlib
import Definitions.hex_fa.hex_e7.Def_PlanckThermal_Basic

open Matrix
open scoped ComplexOrder

namespace PlanckThermal

/-- **Eq. (A.4)** (p. SM 1). The Bures angle `D_A` and the Bures distance `D_B` are both distances
on the set of density matrices of any finite dimension: symmetric, nonnegative, zero exactly on
equal states, and satisfying the triangle inequality `D(ρ, σ) + D(σ, κ) ≥ D(ρ, κ)`. -/
theorem eq_A4 {d : Type} [Fintype d] [DecidableEq d] :
    (∀ ρ σ κ : Matrix d d ℂ, IsDensity ρ → IsDensity σ → IsDensity κ →
        buresAngle ρ σ = buresAngle σ ρ ∧ 0 ≤ buresAngle ρ σ ∧
        (buresAngle ρ σ = 0 ↔ ρ = σ) ∧
        buresAngle ρ κ ≤ buresAngle ρ σ + buresAngle σ κ) ∧
    (∀ ρ σ κ : Matrix d d ℂ, IsDensity ρ → IsDensity σ → IsDensity κ →
        buresDist ρ σ = buresDist σ ρ ∧ 0 ≤ buresDist ρ σ ∧
        (buresDist ρ σ = 0 ↔ ρ = σ) ∧
        buresDist ρ κ ≤ buresDist ρ σ + buresDist σ κ) := by sorry

end PlanckThermal
