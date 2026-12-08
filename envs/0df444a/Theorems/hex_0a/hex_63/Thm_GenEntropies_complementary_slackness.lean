-- Prove2me | Theorems.hex_0a.hex_63.Thm_GenEntropies_complementary_slackness
-- name    : GenEntropies.complementary_slackness
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:04:52.766514+00:00
-- url     : https://prove2.me/theorems/0a636db0-eef0-54d6-82b2-71878f69e81f
-- title:
--   Complementary slackness (16)-(18): $(\mu\rho-X)Q=\sigma Q$, $QX=X$, $[Q,X]=0$, $Q(\mu\rho-\sigma)_+=(\mu\rho-\sigma)_+$, $\mathrm{Tr}Q\rho=\epsilon$ if $\mu>0$ (corrected: (17))
-- statement:
--   Let $\rho\in\mathcal S_\le(\mathcal H)$, $\sigma\succeq0$, $\varepsilon>0$, let $Q$ be primal optimal and $(\mu,X)$ dual optimal for the SDP of $2^{-D^\varepsilon_H(\rho\|\sigma)}$. Then $(\mu\rho-X)Q=\sigma Q$ (16), $QX=X$ (18), $[Q,X]=0$, $Q(\mu\rho-\sigma)_+=(\mu\rho-\sigma)_+$ (the positive part of $\mu\rho-\sigma$ lies in the eigenvalue-1 eigenspace of $Q$), and $\operatorname{Tr}Q\rho=\varepsilon$ (17) whenever $\mu>0$.
--
--   Differences from the source:
--   - correction: (17) Tr[Qρ] = ε for every primal-optimal Q and dual-optimal (µ, X) → Tr(Qρ) = ε under µ > 0; reason: false when µ = 0: ρ = |0⟩⟨0|, σ = |1⟩⟨1|, ε = 1/2; Q = |0⟩⟨0| is primal optimal (value 0) with Tr Qρ = 1, and (µ, X) = (0, 0) is dual optimal; the zero duality gap gives only µ(Tr Qρ − ε) = 0
--   - encoding: the positive part of (µρ − σ) is in the eigenspace of Q with eigenvalue 1 → Q · posPart(µρ − σ) = posPart(µρ − σ), posPart by spectral calculus λ ↦ max λ 0; reason: the same statement written as an operator identity
-- source:
--   Dupuis, Krämer, Faist, Renes, Renner, Generalized Entropies, arXiv:1211.3141v2, Complementary slackness, Eqs. (16)-(18) (p. 8)

import Mathlib
import Definitions.hex_61.hex_10.Def_GenEntropies_Entropies

set_option autoImplicit false

open Matrix ComplexOrder Kronecker MatrixMap Filter Topology

namespace GenEntropies

/-- Complementary slackness, arXiv:1211.3141v2, Eqs. (16)-(18), p. 8. For `ρ ∈ S≤(H)`, `σ ≥ 0`,
`ε > 0`, a primal-optimal `Q` and a dual-optimal `(μ, X)` of the SDP for `2^{−D^ε_H(ρ‖σ)}`:
(16) `(μρ − X)Q = σQ`; (18) `QX = X`; `[Q, X] = 0`; the positive part of `μρ − σ` lies in the
eigenvalue-1 eigenspace of `Q`, `Q (μρ − σ)_+ = (μρ − σ)_+`; and (17) `Tr Qρ = ε` when `μ > 0`. -/
theorem complementary_slackness {d : Type*} [Fintype d] [DecidableEq d] (ρ σ : Matrix d d ℂ)
    (hρ : IsSubState ρ) (hσ : σ.PosSemidef) (ε : ℝ) (hε : 0 < ε) (Q : Matrix d d ℂ)
    (hQ : IsPrimalOpt ε ρ σ Q) (μ : ℝ) (X : Matrix d d ℂ) (hμX : IsDualOpt ε ρ σ μ X) :
    ((μ : ℂ) • ρ - X) * Q = σ * Q ∧ Q * X = X ∧ Q * X = X * Q ∧
      Q * posPart ((μ : ℂ) • ρ - σ) = posPart ((μ : ℂ) • ρ - σ) ∧
      (0 < μ → (Q * ρ).trace.re = ε) := by sorry

end GenEntropies
