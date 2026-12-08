-- Prove2me | Theorems.hex_05.hex_52.Thm_RenyiCMI_lemma_23
-- name    : RenyiCMI.lemma_23
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:48:26.636548+00:00
-- url     : https://prove2.me/theorems/0552587b-a6c9-5473-93b6-faf164d80068
-- title:
--   Lemma 23: monotonicity of $\tilde\Delta_\alpha$ under operations on one system, positive definite inputs, $\alpha\in[1/2,1)\cup(1,\infty)$
-- statement:
--   Let $\rho_{ABC},\tau_{AC},\theta_{BC},\omega_C$ be positive definite states, $\mathcal N_{A\to A'}$, $\mathcal M_{B\to B'}$ quantum operations and $\alpha\in[1/2,1)\cup(1,\infty)$. Then
--   $$\tilde\Delta_\alpha(\rho,\tau,\omega,\theta)\ge\tilde\Delta_\alpha(\mathcal M(\rho),\tau,\omega,\mathcal M(\theta)),\ \ \tilde\Delta_\alpha(\rho,\omega,\tau,\theta)\ge\tilde\Delta_\alpha(\mathcal M(\rho),\omega,\tau,\mathcal M(\theta)),$$
--   $$\tilde\Delta_\alpha(\rho,\omega,\theta,\tau)\ge\tilde\Delta_\alpha(\mathcal N(\rho),\omega,\theta,\mathcal N(\tau)),\ \ \tilde\Delta_\alpha(\rho,\theta,\omega,\tau)\ge\tilde\Delta_\alpha(\mathcal N(\rho),\theta,\omega,\mathcal N(\tau)).\qquad(6.16)\text{-}(6.19)$$
--
--   Differences from the source:
--   - reading: right-hand sides with channel outputs M(ρ), M(θ), N(ρ), N(τ), which may be rank-deficient → evaluated with the generalized-inverse powers (no positive definiteness of the outputs assumed); reason: the paper's convention after (6.2) (p. 19); positive definiteness is assumed of the inputs only, as printed
--   - encoding: states ρ ∈ S(H) on finite-dimensional Hilbert spaces H_A, H_B, H_C → matrices over finite types with WildeQIT.IsDensityOperator (PSD, trace one); tripartite operators on A × (B × C); reason: finite-dimensional, the same objects (p. 5)
--   - encoding: S(H)++ → Matrix.PosDef together with WildeQIT.IsDensityOperator; reason: the same set (p. 5)
--   - encoding: powers and logarithms of PSD operators with generalized inverses and implicit identities (p. 6, p. 8) → gpow X p = cfc (x ↦ if x = 0 then 0 else x^p), mlog = cfc Real.log, embeddings onAC / onBC / onC = I ⊗ ·; supports compared as ranges of the embedded operators; reason: exactly the convention of Section 3 (X^0 = support projection, log 0 := 0 on the kernel, natural log)
--   - encoding: Δ_α(ρ, X, Y, Z) / Δ̃_α(ρ, X, Y, Z), the variant fixed by the order of the last three arguments → deltaα o ρ τ ω θ α / deltaTα o ρ τ ω θ α with an explicit o : Ordering and fixed argument roles ρ, τ_AC, ω_C, θ_BC; reason: the paper identifies each variant by the operator ordering of its last three arguments (p. 14); same quantity
--   - encoding: real Rényi quantities (α−1)⁻¹ log Q, with the value ±∞ possible → EReal-valued (α−1)⁻¹ · elog Q with elog 0 = −∞; infima and suprema in EReal; reason: Lean convention; equal to the paper's value wherever it is finite; no default value enters
--   - encoding: quantum operations N_{A→A′}, M_{B→B′} (CPTP maps, p. 6) → ℂ-linear maps with the published MomentPolytopes.QuantumFunctionals.IsCPTP, acting as N ⊗ id (chanFirst) or id_A ⊗ M ⊗ id_C (chanMid); A′, B′ arbitrary finite types; reason: the standard definition of a channel; same maps
-- source:
--   M. Berta, K. P. Seshadreesan, M. M. Wilde, Rényi generalizations of the conditional quantum mutual information, arXiv:1403.6102v6, Lemma 23, p. 21 (PDF 21)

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

/-- **Lemma 23** (arXiv:1403.6102v6, p. 21, Eqs. (6.16)-(6.19)). For positive definite
`ρ_ABC, τ_AC, θ_BC, ω_C`, CPTP `N : A → A'`, `M : B → B'` and `α ∈ [1/2,1) ∪ (1,∞)`, `Δ̃_α` in the
orderings `(τ,ω,θ)`, `(ω,τ,θ)` does not increase under `M` on `ρ` and `θ`, and in `(ω,θ,τ)`,
`(θ,ω,τ)` under `N` on `ρ` and `τ` (outputs evaluated with generalized inverses). -/
theorem lemma_23 {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C]
    {A' B' : Type} [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
    (ρ : Matrix (A × B × C) (A × B × C) ℂ) (hρ : WildeQIT.IsDensityOperator ρ)
    (τ : Matrix (A × C) (A × C) ℂ) (hτ : WildeQIT.IsDensityOperator τ)
    (θ : Matrix (B × C) (B × C) ℂ) (hθ : WildeQIT.IsDensityOperator θ)
    (ω : Matrix C C ℂ) (hω : WildeQIT.IsDensityOperator ω)
    (hρpd : ρ.PosDef) (hτpd : τ.PosDef) (hθpd : θ.PosDef) (hωpd : ω.PosDef)
    (N : Matrix A A ℂ →ₗ[ℂ] Matrix A' A' ℂ) (hN : MomentPolytopes.QuantumFunctionals.IsCPTP N)
    (M : Matrix B B ℂ →ₗ[ℂ] Matrix B' B' ℂ) (hM : MomentPolytopes.QuantumFunctionals.IsCPTP M)
    (α : ℝ) (hα : α ∈ Set.Ico (1 / 2) 1 ∪ Set.Ioi 1) :
    deltaTα .tau_omega_theta (chanMid M ρ) τ ω (chanFirst M θ) α ≤ deltaTα .tau_omega_theta ρ τ ω θ α ∧
    deltaTα .omega_tau_theta (chanMid M ρ) τ ω (chanFirst M θ) α ≤ deltaTα .omega_tau_theta ρ τ ω θ α ∧
    deltaTα .omega_theta_tau (chanFirst N ρ) (chanFirst N τ) ω θ α ≤ deltaTα .omega_theta_tau ρ τ ω θ α ∧
    deltaTα .theta_omega_tau (chanFirst N ρ) (chanFirst N τ) ω θ α ≤ deltaTα .theta_omega_tau ρ τ ω θ α := by sorry

end RenyiCMI
