-- Prove2me | Theorems.hex_36.hex_a0.Thm_GenEntropies_lemma_A_4
-- name    : GenEntropies.lemma_A_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:22.45462+00:00
-- url     : https://prove2.me/theorems/36a0bde1-8e75-51cb-8dbf-54ee6080bf66
-- title:
--   Lemma A.4: $P(\psi,(G\otimes1)\psi(G\otimes1)^\dagger)\le\sqrt{\mathrm{Tr}\Delta(2-\mathrm{Tr}\Delta)}$, $G=\sigma^{1/2}(\sigma+\Delta)^{-1/2}$ (corrected: $\mathrm{Tr}\Delta\le1$, $\Delta\ge0$)
-- statement:
--   Let $\rho\in\mathcal S(\mathcal H)$, $\sigma,\Delta\succeq0$ with $\rho\le\sigma+\Delta$ and $\operatorname{Tr}\Delta\le1$, let $G=\sigma^{1/2}(\sigma+\Delta)^{-1/2}$ with the generalized inverse on the support, and let $|\psi\rangle\in\mathcal H\otimes\mathcal H$ be a purification of $\rho$ ($\operatorname{Tr}_2|\psi\rangle\langle\psi|=\rho$). Then $P\big(\psi,(G\otimes1)\psi(G\otimes1)^\dagger\big)\le\sqrt{\operatorname{Tr}\Delta\,(2-\operatorname{Tr}\Delta)}$.
--
--   Differences from the source:
--   - correction: no bound on Tr ∆ → Tr ∆ ≤ 1; reason: the printed bound is false for 1 < Tr ∆ < 2: ρ = |1⟩⟨1|, σ = |0⟩⟨0|, ∆ = (3/2)|1⟩⟨1| on ℂ² give G = |0⟩⟨0|, (G ⊗ 1)ψ = 0, P = 1 > √(3/4); step (120) squares F ≥ 1 − Tr ∆, which needs 1 − Tr ∆ ≥ 0; every use in the paper has Tr ∆ ≤ ε ≤ 1 (Prop. 4.1) or Tr ∆ ≤ ε′ (Prop. 5.1, non-trivial only for ε′ ≤ 1/2). Excluded cases: Tr ∆ > 1
--   - correction: ∆ unrestricted in the hypotheses → ∆ ⪰ 0; reason: the printed bound is false for non-positive ∆ even with 0 ≤ Tr ∆ ≤ 1: ρ = |0⟩⟨0|, σ = |1⟩⟨1|, ∆ = diag(1, −1/2) on ℂ² satisfy ρ ≤ σ + ∆ = diag(1, 1/2) and Tr ∆ = 1/2, but G = diag(0, √2), (G ⊗ 1)ψ = 0 for ψ = |00⟩, P = 1 > √(3/4); the proof uses √(σ + ∆) ≥ √σ, and every use has ∆ = X/µ ⪰ 0. Excluded cases: ∆ not positive semidefinite
--   - reading: the inverse is taken on the support of σ → (σ + ∆)^{−1/2} as the generalized inverse square root on supp(σ + ∆) ⊇ supp σ (pinvSqrt); reason: the reading that makes G(σ + ∆)G† = σ as used in Propositions 4.1 and 5.1
--   - encoding: |ψ⟩ ∈ S(H ⊗ H) a purification of ρ → a vector ψ on d × d with Tr_2 |ψ⟩⟨ψ| = ρ; reason: normalization of ψ follows from Tr ρ = 1
-- source:
--   Dupuis, Krämer, Faist, Renes, Renner, Generalized Entropies, arXiv:1211.3141v2, Lemma A.4, p. 17

import Mathlib
import Definitions.hex_61.hex_10.Def_GenEntropies_Entropies

set_option autoImplicit false

open Matrix ComplexOrder Kronecker MatrixMap Filter Topology

namespace GenEntropies

/-- Lemma A.4, arXiv:1211.3141v2, p. 17, Eq. (112) (corrected: `Tr ∆ ≤ 1`, `∆ ≥ 0`). For a state
`ρ`, `σ, ∆ ≥ 0` with `ρ ≤ σ + ∆` and `Tr ∆ ≤ 1`, `G := σ^{1/2}(σ + ∆)^{−1/2}` (generalized inverse
on the support), and a purification `|ψ⟩ ∈ H ⊗ H` of `ρ` (`Tr_2 |ψ⟩⟨ψ| = ρ`):
`P(ψ, (G ⊗ 1)ψ(G ⊗ 1)†) ≤ √(Tr ∆ (2 − Tr ∆))`. -/
theorem lemma_A_4 {d : Type*} [Fintype d] [DecidableEq d] (ρ σ Δ : Matrix d d ℂ)
    (hρ : IsState ρ) (hσ : σ.PosSemidef) (hΔ : Δ.PosSemidef) (hle : (σ + Δ - ρ).PosSemidef)
    (hΔ1 : Δ.trace.re ≤ 1) (ψ : d × d → ℂ) (hpur : ptraceB (proj ψ) = ρ) :
    purifiedDist (proj ψ)
        ((msqrt σ * pinvSqrt (σ + Δ)) ⊗ₖ (1 : Matrix d d ℂ) * proj ψ *
          ((msqrt σ * pinvSqrt (σ + Δ)) ⊗ₖ (1 : Matrix d d ℂ))ᴴ) ≤
      Real.sqrt (Δ.trace.re * (2 - Δ.trace.re)) := by sorry

end GenEntropies
