-- Prove2me | Theorems.hex_2e.hex_1b.Thm_IndistCorr_sec_6_2_1_span_optimal
-- name    : IndistCorr.sec_6_2_1_span_optimal
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:06:17.14452+00:00
-- url     : https://prove2.me/theorems/2e1bbcfb-917e-53bf-ab7f-8bfd1f3d0ff1
-- title:
--   Section 6.2.1 (p. 32): if the tangent set $T_W$ spans $S(\mathbb C^K\otimes\mathbb C^K)$, the bosonic $k$-Slater witness $W$ is optimal
-- statement:
--   Let $W$ be a bosonic $k$-Slater witness. If the set $T_W=\{|\psi\rangle:\langle\psi|W|\psi\rangle=0\}$ (88) of pure tangent states of Slater rank $<k$ spans the complete Hilbert space $S(\mathbb C^K\otimes\mathbb C^K)$, then $W$ is an optimal $k$-Slater witness: no bosonic $k$-Slater witness detects a strictly larger set of states.
--
--   Differences from the source:
--   - encoding: T_W spans S(ℂ^K⊗ℂ^K); "optimal" = no finer witness, "finer" = detects more states → every symmetric vector lies in the ℂ-span of T_W; no witness W′ with {ρ : W detects ρ} ⊊ {ρ : W′ detects ρ}; reason: T_W ⊆ S, so the span condition is equality with S; definitions of Section 5.2.1 applied to bosons as the page says
--   - encoding: |ψ_{<k}⟩, R(δ), operators acting in S(ℂ^K⊗ℂ^K) → IsLtVecB (normalized symmetric vector of Slater rank < k), rangeOp, operators supported on the symmetric subspace (first quantization); reason: the paper's objects (Definitions 5.2', 5.3'); same instances
-- source:
--   K. Eckert, J. Schliemann, D. Bruß, M. Lewenstein, Quantum Correlations in Systems of Indistinguishable Particles, arXiv:quant-ph/0203060v1, Section 6.2.1, p. 32 (PDF 32), Eq. (88)

import Mathlib
import Definitions.hex_d7.hex_ea.Def_IndistCorr_Basic
import Definitions.hex_08.hex_5f.Def_IndistCorr_MixedStates

namespace IndistCorr

open Matrix
open scoped ComplexOrder Kronecker

/-- **Section 6.2.1** (arXiv:quant-ph/0203060v1, p. 32). If the tangent set `T_W` (88) of pure
states of Slater rank `< k` with `⟨ψ|W|ψ⟩ = 0` spans `S(ℂ^K⊗ℂ^K)`, then the bosonic `k`-Slater
witness `W` is optimal. -/
theorem sec_6_2_1_span_optimal (K k : ℕ) (W : Matrix (Fin K × Fin K) (Fin K × Fin K) ℂ)
    (hW : IsWitnessB K k W)
    (hspan : ∀ ψ, IsSymVec ψ → ψ ∈ Submodule.span ℂ (tangentSetB K k W)) :
    IsOptimalWitnessB K k W := by sorry

end IndistCorr
