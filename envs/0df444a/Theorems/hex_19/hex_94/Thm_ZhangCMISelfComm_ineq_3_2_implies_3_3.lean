-- Prove2me | Theorems.hex_19.hex_94.Thm_ZhangCMISelfComm_ineq_3_2_implies_3_3
-- name    : ZhangCMISelfComm.ineq_3_2_implies_3_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:28:16.944752+00:00
-- url     : https://prove2.me/theorems/199484ae-1587-587a-9887-0e3deaf51d3c
-- title:
--   Section 3 — Eq. (3.2) implies Eq. (3.3): $I(A:C|B)_\rho\ge\frac{1}{8\ln2}\|[M,M^\dagger]\|_1^2$
-- statement:
--   Let $\rho_{ABC}$ be a density matrix on $\mathcal H_A\otimes\mathcal H_B\otimes\mathcal H_C$ (finite-dimensional), $M$ as in Theorem 2.1, entropies in bits and $\|\cdot\|_1$ the trace norm. If
--   $$I(A:C|B)_\rho\ \ge\ \frac{1}{2\ln2}\max\big\{\|\rho_{ABC}-MM^\dagger\|_1^2,\ \|\rho_{ABC}-M^\dagger M\|_1^2\big\}\qquad(3.2)$$
--   then
--   $$I(A:C|B)_\rho\ \ge\ \frac{1}{8\ln2}\,\|[M,M^\dagger]\|_1^2.\qquad(3.3)$$
--
--   Differences from the source:
--   - generalization: if the conjecture (3.2) holds [for all tripartite states], then (3.3) [for all tripartite states] → for each state ρ_ABC: (3.2) for ρ_ABC implies (3.3) for the same ρ_ABC; reason: applying the per-state implication to every state gives the paper's statement
--   - encoding: finite-dimensional complex Hilbert spaces H_A, H_B, H_C (p. 1) → finite index types A, B, C : Type; operators are complex matrices indexed by A × (B × C); reason: every finite-dimensional space is ℂ^d for a finite type in Type; register order A, B, C fixed once for the mission
--   - reading: ρ_B^{-1/2} (not defined by the paper when ρ_B is singular) → generalized inverse square root cfc (x ↦ x^(-1/2)): λ^{-1/2} on positive eigenvalues, 0 on the kernel; reason: notation; Theorem 1.1, which the proof invokes, works under supp ρ ⊆ supp σ only, and the statements hold for singular ρ_B with this reading; no invertibility is assumed
--   - reading: S(ρ) = −Tr(ρ log ρ), base of log not fixed; constants 1/(2 ln 2), 1/(8 ln 2) → entropies in bits (log base 2, 0 log 0 = 0); reason: 1/(2 ln 2) is Pinsker's constant when entropy is measured in bits, as in the quoted (1.5)-(1.6)
-- source:
--   L. Zhang, Conditional mutual information and self-commutator, arXiv:1212.5023v2, Section 3 (Eq. (3.2) implies Eq. (3.3)), p. 6

import Mathlib
import Definitions.hex_75.hex_8d.Def_ZhangCMISelfComm_Conjectures

namespace ZhangCMISelfComm

/-- L. Zhang, arXiv:1212.5023v2, Section 3 (p. 6): for every tripartite state `ρ_ABC`, if
(3.2) `I(A:C|B)_ρ ≥ (1/(2 ln 2)) max{‖ρ − MM†‖₁², ‖ρ − M†M‖₁²}` holds, then
(3.3) `I(A:C|B)_ρ ≥ (1/(8 ln 2)) ‖[M, M†]‖₁²` holds. -/
theorem ineq_3_2_implies_3_3 {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (ρ : Matrix (A × (B × C)) (A × (B × C)) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ)
    (h32 : Ineq32 ρ) : Ineq33 ρ := by sorry

end ZhangCMISelfComm
