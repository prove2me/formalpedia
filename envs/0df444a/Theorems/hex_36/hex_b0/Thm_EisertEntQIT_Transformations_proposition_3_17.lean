-- Prove2me | Theorems.hex_36.hex_b0.Thm_EisertEntQIT_Transformations_proposition_3_17
-- name    : EisertEntQIT.Transformations.proposition_3_17
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:12:03.073797+00:00
-- url     : https://prove2.me/theorems/36b08cd8-5886-5c64-8048-ae8fd6a47321
-- title:
--   Proposition 3.17 — a fixed mixed state σ with, for every δ > 0, a close mixed ρ reachable under ELOCC but not under LOCC
-- statement:
--   There exists a mixed state $\sigma$ on $\mathcal H=\mathbb C^5\otimes\mathbb C^5$ such that for every $\delta>0$ there exists a mixed state $\rho$ with $F(\sigma,\rho)>1-\delta$ (Eq. (3.93)), where $F(\sigma,\rho)=\big(\mathrm{tr}[(\sqrt\sigma\rho\sqrt\sigma)^{1/2}]\big)^2$ (Eq. (3.92)), such that $\sigma\not\to\rho$ under LOCC but $\sigma\to\rho$ under ELOCC. The quantifier order is the printed one ($\exists\sigma\,\forall\delta\,\exists\rho$).
--
--   Differences from the source:
--   - reading: "there exist states σ … there exist states ρ" → σ and ρ are mixed (not of the form |v⟩⟨v|); reason: the sentence introducing the proposition says "The statement for mixed states can then be formulated as follows" and the caption of Fig. 3.7 (p. 73) speaks of "other mixed states"; requiring mixedness only strengthens the existence claim
--   - generalization: states in S(H) for the chapter's H → states on H = ℂ⁵ ⊗ ℂ⁵; reason: the construction lives on ℂ⁵ ⊗ ℂ⁵; existence there implies the book's existence claim
--   - encoding: F(σ, ρ) = (tr[(√σ ρ √σ)^{1/2}])² → QAlgorithms.rootFidelity σ ρ ^ 2 (published, cfc Real.sqrt); reason: the same formula
--   - encoding: σ → ρ under ELOCC: a Hilbert space K = K_A ⊗ K_B and a pure state ω with σ ⊗ ω → ρ ⊗ ω under LOCC (Eqs. (3.32)-(3.33)) → ELOCCReach: finite types K_A, K_B, a unit vector w, LOCCReach (σ ⊗ |w⟩⟨w|) (ρ ⊗ |w⟩⟨w|) on (H_A ⊗ K_A) ⊗ (H_B ⊗ K_B); reason: finite-dimensional catalysts, as throughout the chapter; the book's "ω ∈ S(H)" (p. 62) is read ω ∈ S(K)
--   - reading: LOCC operations: "any number of rounds of performing measurements and communicating the results" (p. 14) → published WildeQIT.EntManip.IsLOCC: finite compositions of one-way rounds in either direction, arbitrary finite-dimensional intermediate local systems, trace preserving; reason: each LOCC protocol of the book has finitely many rounds; the book gives no formal definition (PDF 23-24)
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Proposition 3.17, p. 74

import Mathlib
import Definitions.hex_d7.hex_72.Def_QAlgorithms_Defs_QuantumInformation
import Definitions.hex_ca.hex_48.Def_EisertEntQIT_Transformations_LOCC

open scoped ComplexConjugate ComplexOrder Matrix Kronecker

namespace EisertEntQIT.Transformations

open QAlgorithms (pureDensity traceLeft traceRight IsDensityMatrix)

/-- **Proposition 3.17** (Eisert, arXiv:quant-ph/0610253v1, p. 74, PDF 84). "The statement for
mixed states": there exist (mixed) states `σ ∈ S(H)` (on `H = ℂ⁵ ⊗ ℂ⁵`) such that for every
`δ > 0` there exist (mixed) states `ρ ∈ S(H)` with `F(σ, ρ) > 1 − δ` (Eq. (3.93)), where
`F(σ, ρ) = (tr[(√σ ρ √σ)^{1/2}])²` (Eq. (3.92)), and `σ ↛ ρ` under LOCC but `σ → ρ` under ELOCC.
The quantifier order is the printed one: one `σ` serves every `δ`. -/
theorem proposition_3_17 :
    ∃ σ : Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) ℂ,
      IsDensityMatrix σ ∧ (¬ ∃ v : EuclideanSpace ℂ (Fin 5 × Fin 5), σ = pureDensity v) ∧
      ∀ δ : ℝ, 0 < δ → ∃ ρ : Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) ℂ,
        IsDensityMatrix ρ ∧ (¬ ∃ v : EuclideanSpace ℂ (Fin 5 × Fin 5), ρ = pureDensity v) ∧
        1 - δ < QAlgorithms.rootFidelity σ ρ ^ 2 ∧
        ¬ LOCCReach σ ρ ∧ ELOCCReach σ ρ := by sorry

end EisertEntQIT.Transformations
