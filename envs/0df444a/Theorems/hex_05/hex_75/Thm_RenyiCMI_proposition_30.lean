-- Prove2me | Theorems.hex_05.hex_75.Thm_RenyiCMI_proposition_30
-- name    : RenyiCMI.proposition_30
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:50:28.041672+00:00
-- url     : https://prove2.me/theorems/0575a50a-a41f-5976-947f-7b0710026aed
-- title:
--   Proposition 30: monotonicity of $\Delta_{\max}$ under operations on one system (6.49)-(6.52)
-- statement:
--   Let $\rho_{ABC},\tau_{AC},\theta_{BC},\omega_C$ be positive definite states and $\mathcal N_{A\to A'}$, $\mathcal M_{B\to B'}$ quantum operations. Then $\Delta_{\max}$ in the orderings $(\tau,\omega,\theta)$, $(\omega,\tau,\theta)$ does not increase when $\mathcal M$ is applied to $\rho_{ABC}$ and $\theta_{BC}$, and in the orderings $(\omega,\theta,\tau)$, $(\theta,\omega,\tau)$ when $\mathcal N$ is applied to $\rho_{ABC}$ and $\tau_{AC}$ (6.49)-(6.52).
--
--   Differences from the source:
--   - reading: Δ_max of channel outputs (possibly rank-deficient) → evaluated by the operator-inequality form (6.42); reason: (6.42) is the form the proof (6.53)-(6.55) uses; it equals (6.41) whenever both are defined
--   - encoding: states ρ ∈ S(H) on finite-dimensional Hilbert spaces H_A, H_B, H_C → matrices over finite types with WildeQIT.IsDensityOperator (PSD, trace one); tripartite operators on A × (B × C); reason: finite-dimensional, the same objects (p. 5)
--   - encoding: S(H)++ → Matrix.PosDef together with WildeQIT.IsDensityOperator; reason: the same set (p. 5)
--   - encoding: powers and logarithms of PSD operators with generalized inverses and implicit identities (p. 6, p. 8) → gpow X p = cfc (x ↦ if x = 0 then 0 else x^p), mlog = cfc Real.log, embeddings onAC / onBC / onC = I ⊗ ·; supports compared as ranges of the embedded operators; reason: exactly the convention of Section 3 (X^0 = support projection, log 0 := 0 on the kernel, natural log)
--   - encoding: Δ_α(ρ, X, Y, Z) / Δ̃_α(ρ, X, Y, Z), the variant fixed by the order of the last three arguments → deltaα o ρ τ ω θ α / deltaTα o ρ τ ω θ α with an explicit o : Ordering and fixed argument roles ρ, τ_AC, ω_C, θ_BC; reason: the paper identifies each variant by the operator ordering of its last three arguments (p. 14); same quantity
--   - encoding: Δ_max by (6.41) = (6.42) → deltaMax by the operator-inequality form (6.42): EReal sInf of {λ : e^λ K − ρ ⪰ 0}; reason: (6.41) = (6.42) for positive definite arguments, as printed
--   - encoding: quantum operations N_{A→A′}, M_{B→B′} (CPTP maps, p. 6) → ℂ-linear maps with the published MomentPolytopes.QuantumFunctionals.IsCPTP, acting as N ⊗ id (chanFirst) or id_A ⊗ M ⊗ id_C (chanMid); A′, B′ arbitrary finite types; reason: the standard definition of a channel; same maps
-- source:
--   M. Berta, K. P. Seshadreesan, M. M. Wilde, Rényi generalizations of the conditional quantum mutual information, arXiv:1403.6102v6, Proposition 30, p. 25 (PDF 25)

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_15.hex_c5.Def_MomentPolytopes_QuantumFunctionals_RelativeEntropy
import Definitions.hex_3d.hex_33.Def_RenyiCMI_Basic
import Definitions.hex_dd.hex_4b.Def_RenyiCMI_Core
import Definitions.hex_9b.hex_f3.Def_RenyiCMI_Optimized

namespace RenyiCMI

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

/-- **Proposition 30** (arXiv:1403.6102v6, p. 25, Eqs. (6.49)-(6.52)). For positive definite
`ρ_ABC, τ_AC, θ_BC, ω_C` and CPTP `N : A → A'`, `M : B → B'`, `Δ_max` in the orderings `(τ,ω,θ)`,
`(ω,τ,θ)` does not increase under `M` on `ρ` and `θ`, and in `(ω,θ,τ)`, `(θ,ω,τ)` under `N` on `ρ`
and `τ` (`Δ_max` by the operator-inequality form (6.42)). -/
theorem proposition_30 {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C]
    {A' B' : Type} [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
    (ρ : Matrix (A × B × C) (A × B × C) ℂ) (hρ : WildeQIT.IsDensityOperator ρ)
    (τ : Matrix (A × C) (A × C) ℂ) (hτ : WildeQIT.IsDensityOperator τ)
    (θ : Matrix (B × C) (B × C) ℂ) (hθ : WildeQIT.IsDensityOperator θ)
    (ω : Matrix C C ℂ) (hω : WildeQIT.IsDensityOperator ω)
    (hρpd : ρ.PosDef) (hτpd : τ.PosDef) (hθpd : θ.PosDef) (hωpd : ω.PosDef)
    (N : Matrix A A ℂ →ₗ[ℂ] Matrix A' A' ℂ) (hN : MomentPolytopes.QuantumFunctionals.IsCPTP N)
    (M : Matrix B B ℂ →ₗ[ℂ] Matrix B' B' ℂ) (hM : MomentPolytopes.QuantumFunctionals.IsCPTP M) :
    deltaMax .tau_omega_theta (chanMid M ρ) τ ω (chanFirst M θ) ≤ deltaMax .tau_omega_theta ρ τ ω θ ∧
    deltaMax .omega_tau_theta (chanMid M ρ) τ ω (chanFirst M θ) ≤ deltaMax .omega_tau_theta ρ τ ω θ ∧
    deltaMax .omega_theta_tau (chanFirst N ρ) (chanFirst N τ) ω θ ≤ deltaMax .omega_theta_tau ρ τ ω θ ∧
    deltaMax .theta_omega_tau (chanFirst N ρ) (chanFirst N τ) ω θ ≤ deltaMax .theta_omega_tau ρ τ ω θ := by sorry

end RenyiCMI
