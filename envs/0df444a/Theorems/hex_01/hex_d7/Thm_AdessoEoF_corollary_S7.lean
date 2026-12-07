-- Prove2me | Theorems.hex_01.hex_d7.Thm_AdessoEoF_corollary_S7
-- name    : AdessoEoF.corollary_S7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:15:05.550484+00:00
-- url     : https://prove2.me/theorems/01d72d7a-b7bd-5f57-8e10-40b6da2f24de
-- title:
--   Corollary S7 — $E_F(\omega)\ge\sum_jE_F^G(V_j)$; additivity and $E_C=E_F=E_F^G$ for two-mode Gaussian states
-- statement:
--   1. Let $\omega$ be a finite-energy state of a bipartite system containing $m$ disjoint mode pairs $(A_j,B_j)$, $A_j$ on Alice's side and $B_j$ on Bob's, and let $V_j$ be the covariance matrix of the pair $(A_j,B_j)$. Then
--   $$
--   E_F(\omega)\ge\sum_jE_F^G(V_j).
--   $$
--   2. For two-mode Gaussian states $\sigma_1,\dots,\sigma_m$: $E_F(\bigotimes_j\sigma_j)=\sum_jE_F(\sigma_j)$.
--   3. For every two-mode Gaussian state $\sigma$ with covariance $V_\sigma$: $E_C(\sigma)=E_F(\sigma)=E_F^G(V_\sigma)$, where $E_F(\sigma^{\otimes n})/n\to E_F(\sigma)$.
--
--   The entanglement of formation is additive on all products of two-mode Gaussian states and equals the entanglement cost.
--
--   Differences from the source:
--   - reading: $E_F$ as the infimum over pure-state decompositions $\rho=\sum_j p_j|\psi_j\rangle\langle\psi_j|$ (Eq. (1)); Sec. S2 also mentions decompositions by probability measures → infimum over countable decompositions (indexed by $\mathbb N$, components arbitrary unit vectors), valued in $[0,\infty]$; reason: Eq. (1) is the definition the paper states; finite ensembles are padded with zero weights
--   - reading: $E_F^G(V)$: the convex roof restricted to Gaussian pure ensembles → the covariance form $\inf\{g(\sqrt{\det\gamma_{p,A}}-\tfrac12):\gamma_p\text{ pure},\gamma_p\le V\}$ of Ref. [15], valued in $[0,\infty]$; reason: this is the characterization of Ref. [15] that the paper itself uses in Eq. (17)
--   - encoding: a Gaussian state: Gaussian characteristic (Wigner) function with first moments $d$ and covariance $V$ → a density matrix with finite photon-number moments of all orders whose every quadrature $\ell^{\mathsf T}R$ has the moments of $N(\ell^{\mathsf T}d,\ell^{\mathsf T}V\ell)$; reason: a state is Gaussian iff all quadrature distributions are normal (restriction of the characteristic function to rays); normal laws are moment-determinate
--   - reading: $E_C(\sigma_j)=E_F(\sigma_j)$ → $E_F(\sigma^{\otimes n})/n\to E_F(\sigma)$; reason: the paper identifies $E_C$ with the regularized $E_F$ (p. 3, Refs. [14, 44]); the convergence statement is that identity without assuming the limit exists
--   - encoding: $m$ disjoint mode pairs in a system containing them → injective maps from $\{1,\dots,m\}$ into Alice's and into Bob's modes; reason: same content
-- source:
--   G. Adesso, Optimality of Gaussian Entanglement of Formation, arXiv:2608.01909v3, Corollary S7, p. 15, Eqs. (S105)-(S106)

import Mathlib
import Definitions.hex_e7.hex_74.Def_AdessoEoF_Fock
import Definitions.hex_4b.hex_7a.Def_AdessoEoF_Gaussian

open scoped ENNReal
open Filter Topology

namespace AdessoEoF

/-- **Corollary S7 (superadditivity bound, additivity and entanglement cost).**
arXiv:2608.01909v3, Corollary S7, p. 15, Eqs. (S105)–(S106).
1. Let `ω` be a finite-energy state of a bipartite system (Alice's modes `MA`, Bob's modes `MB`)
   containing `m` disjoint mode pairs `(A_j, B_j)`, and `V_j` the covariance matrix of the pair
   `(A_j, B_j)`. Then `E_F(ω) ≥ ∑_j E_F^G(V_j)`.
2. For two-mode Gaussian states `σ₁, …, σₘ`: `E_F(σ₁ ⊗ ⋯ ⊗ σₘ) = ∑_j E_F(σ_j)`
   (cut `A₁⋯Aₘ : B₁⋯Bₘ`).
3. For every two-mode Gaussian state `σ` with covariance `V_σ`: `E_C(σ) = E_F(σ) = E_F^G(V_σ)`,
   where `E_F(σ^{⊗n})/n → E_F(σ)` (so the regularized entanglement of formation exists and equals
   `E_F(σ)`). -/
theorem corollary_S7 :
    (∀ (MA MB : Type) [Fintype MA] [Fintype MB] [DecidableEq MA] [DecidableEq MB] (m : ℕ)
      (pA : Fin m → MA) (pB : Fin m → MB), Function.Injective pA → Function.Injective pB →
      ∀ ω : BiIdx MA MB → BiIdx MA MB → ℂ, IsDensity ω → energyMat ω < ⊤ →
        ∑ j, EFG2 (covOf (Rpair (pA j) (pB j)) ω) ≤ EF ω) ∧
    (∀ (m : ℕ) (σ : Fin m → TwoModeIdx → TwoModeIdx → ℂ),
      (∀ j, ∃ d V, IsGaussian2 (σ j) d V) → EF (tensorPairs σ) = ∑ j, EF (σ j)) ∧
    (∀ (σ : TwoModeIdx → TwoModeIdx → ℂ) (d : Fin 2 ⊕ Fin 2 → ℝ)
      (V : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ), IsGaussian2 σ d V →
        Tendsto (fun n : ℕ => EF (tensorPow σ n) / n) atTop (𝓝 (EF σ)) ∧ EF σ = EFG2 V) := by sorry

end AdessoEoF
