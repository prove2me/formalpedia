-- Prove2me | Theorems.hex_05.hex_7d.Thm_ZhangCMISelfComm_modified_monotonicity_implies_3_2
-- name    : ZhangCMISelfComm.modified_monotonicity_implies_3_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:28:12.602629+00:00
-- url     : https://prove2.me/theorems/057d8e31-3f9a-5b2f-a5fd-7ccc148ad287
-- title:
--   Section 3 — the modified monotonicity inequality implies Eq. (3.2)
-- statement:
--   Suppose that for all finite-dimensional spaces $\mathcal H,\mathcal H'$, every quantum channel (CPTP linear map) $\Phi$ from operators on $\mathcal H$ to operators on $\mathcal H'$, and all states $\rho,\sigma$ on $\mathcal H$ with $\operatorname{supp}\rho\subseteq\operatorname{supp}\sigma$,
--   $$S(\rho\|\sigma)\ \ge\ S(\Phi(\rho)\|\Phi(\sigma))+\frac{1}{2\ln2}\,\|\rho-\Phi^\dagger_\sigma\circ\Phi(\rho)\|_1^2,$$
--   where $\Phi^\dagger_\sigma$ is the Petz map (1.7). Then for every density matrix $\rho_{ABC}$ on a finite-dimensional $\mathcal H_A\otimes\mathcal H_B\otimes\mathcal H_C$, (3.2) holds:
--   $$I(A:C|B)_\rho\ \ge\ \frac{1}{2\ln2}\max\big\{\|\rho_{ABC}-MM^\dagger\|_1^2,\ \|\rho_{ABC}-M^\dagger M\|_1^2\big\}.$$
--   Entropies and relative entropies are in bits.
--
--   Differences from the source:
--   - encoding: finite-dimensional complex Hilbert spaces H_A, H_B, H_C (p. 1) → finite index types A, B, C : Type; operators are complex matrices indexed by A × (B × C); reason: every finite-dimensional space is ℂ^d for a finite type in Type; register order A, B, C fixed once for the mission
--   - reading: ρ_B^{-1/2} (not defined by the paper when ρ_B is singular) → generalized inverse square root cfc (x ↦ x^(-1/2)): λ^{-1/2} on positive eigenvalues, 0 on the kernel; reason: notation; Theorem 1.1, which the proof invokes, works under supp ρ ⊆ supp σ only, and the statements hold for singular ρ_B with this reading; no invertibility is assumed
--   - reading: S(ρ) = −Tr(ρ log ρ), base of log not fixed; constants 1/(2 ln 2), 1/(8 ln 2) → entropies in bits (log base 2, 0 log 0 = 0); reason: 1/(2 ln 2) is Pinsker's constant when entropy is measured in bits, as in the quoted (1.5)-(1.6)
--   - encoding: S(ρ‖σ) = +∞ unless supp ρ ⊆ supp σ; the inequality for all states ρ, σ → real-valued relative entropy; the hypothesis is required only for pairs with supp ρ ⊆ supp σ; reason: when supp ρ ⊄ supp σ the paper's left side is +∞ and the inequality holds trivially; under the inclusion every relative entropy in it is finite and equals the real formula, so the hypothesis has the same content
--   - reading: quantum channel Φ 'on H' (p. 2); Φ ∈ T(H_A, H_B) in the context of p. 7 → CPTP linear maps between possibly different finite-dimensional spaces (published IsCPTP); reason: the paper applies Theorem 1.1 with Φ = Tr_C and Ψ = Tr_A, which change the space, and the p. 7 context has channels from H_A to H_B
--   - reading: Φ† (not defined in the paper) → adjoint for the Hilbert–Schmidt inner product Tr(X†Y); reason: the standard adjoint in the Petz map; for Φ = Tr_C it is Y ↦ Y ⊗ 1_C, as used in (2.6)
-- source:
--   L. Zhang, Conditional mutual information and self-commutator, arXiv:1212.5023v2, Section 3 (modified monotonicity inequality implies Eq. (3.2)), p. 7

import Mathlib
import Definitions.hex_75.hex_8d.Def_ZhangCMISelfComm_Conjectures

namespace ZhangCMISelfComm

/-- L. Zhang, arXiv:1212.5023v2, Section 3 (p. 7): if the modified monotonicity inequality
`S(ρ‖σ) ≥ S(Φ(ρ)‖Φ(σ)) + (1/(2 ln 2)) ‖ρ − Φ†_σ ∘ Φ(ρ)‖₁²` holds for all finite-dimensional states
`ρ, σ` with `supp ρ ⊆ supp σ` and all quantum channels `Φ`, then (3.2) holds for every
tripartite state `ρ_ABC`. -/
theorem modified_monotonicity_implies_3_2 (hMM : ModifiedMonotonicity)
    {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (ρ : Matrix (A × (B × C)) (A × (B × C)) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ) :
    Ineq32 ρ := by sorry

end ZhangCMISelfComm
