-- Prove2me | Theorems.hex_34.hex_76.Thm_QCloneFan_eq_188
-- name    : QCloneFan.eq_188
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:22:19.275421+00:00
-- url     : https://prove2.me/theorems/34760b30-3b38-5c9c-9d4f-038d25b6ecf8
-- title:
--   Eq. (188) — optimal 1 → M phase-covariant fidelity, attained by (189)-(190) (corrected: fidelity in place of the misprinted (186))
-- statement:
--   For `M ≥ 1`, consider every cloner (181) for equatorial qubits with output in the symmetric subspace: ancilla vectors `|R_{jk}⟩` in any finite ancilla space with `Σ_k ⟨R_{j′k}|R_{jk}⟩ = δ_{jj′}` (182). (i) For every such cloner and every output qubit `i`, the fidelity `F(φ) = ⟨Ψ|ρ_i|Ψ⟩` on `|Ψ⟩ = (|↑⟩ + e^{iφ}|↓⟩)/√2`, averaged over `φ ∈ [0, 2π)`, is at most `F_opt = 1/2 + √(M(M+2))/(4M)` (`M` even), `1/2 + (M+1)/(4M)` (`M` odd); in particular no phase-covariant cloner (fidelity independent of `φ`) exceeds `F_opt`. (ii) The cloners (189) (`M = 2L`) and (190) (`M = 2L+1`) satisfy (182) and give every output qubit the fidelity `F_opt` for every `φ`.
--
--   Differences from the source:
--   - correction: the optimisation of Σ⟨R_{j′k′}|R_{jk}⟩A_{j′k′jk} with A of (186) and F = 2λ_max → the fidelity (185) of the machine itself, averaged over φ; reason: as printed, (186) couples (j, k) with (1−j, k±1) symmetrically and its 2λ_max is 1 for every M ≥ 2 (numerical check, M = 2…6), not (188); the intended A (only k′ = k + 1 with j′ = j + 1, and its transpose) is the φ-average of (185) — stating the fidelity directly removes the misprinted matrix
--   - generalization: the optimum over phase-covariant machines (fidelity independent of φ) → the φ-averaged fidelity of every machine (181) is at most F_opt, and (189)/(190) attain F_opt for every φ; reason: for a phase-covariant machine the average is its fidelity, so the source claim is an instance
--   - encoding: unnormalized ancilla states |R_{jk}⟩ with (182) → vectors R j k in an arbitrary finite ancilla space ℂ^E; output in the symmetric subspace via Dicke states; every output qubit i; reason: the general machine (181); any finite ancilla suffices in finite dimension
-- source:
--   H. Fan, Y.-N. Wang, L. Jing, J.-D. Yue, H.-D. Shi, Y.-L. Zhang, L.-Z. Mu, Quantum Cloning Machines and the Applications, arXiv:1301.2956v4, Sec. V.E, Eq. (188), p. 45

import Mathlib
import Definitions.hex_1a.hex_83.Def_QCloneFan_PhaseCovariant

noncomputable section

namespace QCloneFan

open Matrix MeasureTheory
open scoped ComplexConjugate Kronecker ComplexOrder

/-- **Sec. V.E, Eq. (188)** (arXiv:1301.2956v4, p. 45; Fan et al.), the optimal `1 → M`
phase-covariant fidelity. For `M ≥ 1`, consider every cloner (181) for equatorial qubits with output
in the symmetric subspace: ancilla vectors `|R_{jk}⟩` in any finite ancilla space with
`Σ_k ⟨R_{j′k}|R_{jk}⟩ = δ_{jj′}` (182). (i) For every such cloner and every output qubit `i`, the
fidelity `F(φ) = ⟨Ψ|ρ_i|Ψ⟩` on `|Ψ⟩ = (|↑⟩ + e^{iφ}|↓⟩)/√2`, averaged over `φ ∈ [0, 2π)`, is at most
`F_opt = 1/2 + √(M(M+2))/(4M)` (`M` even), `1/2 + (M+1)/(4M)` (`M` odd); in particular no
phase-covariant cloner (fidelity independent of `φ`) exceeds `F_opt`. (ii) The cloners (189)
(`M = 2L`) and (190) (`M = 2L+1`) satisfy (182) and give every output qubit the fidelity `F_opt`
for every `φ`. -/
theorem eq_188 (M : ℕ) (hM : 1 ≤ M) :
    (∀ (E : Type) [Fintype E] (R : Fin 2 → Fin (M + 1) → E → ℂ), pcFeasible M R →
      ∀ i : Fin M, (1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi), pcFidelity M R φ i ≤
        pcOptimal M) ∧
    pcFeasible M (machine188 M) ∧
    ∀ (φ : ℝ) (i : Fin M), pcFidelity M (machine188 M) φ i = pcOptimal M := by sorry

end QCloneFan
