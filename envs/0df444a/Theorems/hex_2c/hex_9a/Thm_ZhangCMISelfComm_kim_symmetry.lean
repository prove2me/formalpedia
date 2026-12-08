-- Prove2me | Theorems.hex_2c.hex_9a.Thm_ZhangCMISelfComm_kim_symmetry
-- name    : ZhangCMISelfComm.kim_symmetry
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:28:12.849671+00:00
-- url     : https://prove2.me/theorems/2c9aa08b-720e-5564-8c96-3745dc0c9017
-- title:
--   Section 3 (Kim's inequality) — the $MM^\dagger$ and $M^\dagger M$ versions hold or fail together
-- statement:
--   The following are equivalent:
--
--   - for every finite-dimensional $\mathcal H_A,\mathcal H_B,\mathcal H_C$ and every density matrix $\rho_{ABC}$, $I(A:C|B)_\rho\ge\frac{1}{2\ln2}\|\rho_{ABC}-MM^\dagger\|_1^2$;
--   - for every finite-dimensional $\mathcal H_A,\mathcal H_B,\mathcal H_C$ and every density matrix $\rho_{ABC}$, $I(A:C|B)_\rho\ge\frac{1}{2\ln2}\|\rho_{ABC}-M^\dagger M\|_1^2$.
--
--   Here $M$ is the operator of Theorem 2.1, entropies are in bits and $\|\cdot\|_1$ is the trace norm. Neither inequality is asserted.
--
--   Differences from the source:
--   - encoding: finite-dimensional complex Hilbert spaces H_A, H_B, H_C (p. 1) → finite index types A, B, C : Type; operators are complex matrices indexed by A × (B × C); reason: every finite-dimensional space is ℂ^d for a finite type in Type; register order A, B, C fixed once for the mission
--   - reading: ρ_B^{-1/2} (not defined by the paper when ρ_B is singular) → generalized inverse square root cfc (x ↦ x^(-1/2)): λ^{-1/2} on positive eigenvalues, 0 on the kernel; reason: notation; Theorem 1.1, which the proof invokes, works under supp ρ ⊆ supp σ only, and the statements hold for singular ρ_B with this reading; no invertibility is assumed
--   - reading: S(ρ) = −Tr(ρ log ρ), base of log not fixed; constants 1/(2 ln 2), 1/(8 ln 2) → entropies in bits (log base 2, 0 log 0 = 0); reason: 1/(2 ln 2) is Pinsker's constant when entropy is measured in bits, as in the quoted (1.5)-(1.6)
-- source:
--   L. Zhang, Conditional mutual information and self-commutator, arXiv:1212.5023v2, Section 3 (Kim's inequality for MM† is equivalent to the one for M†M), p. 6

import Mathlib
import Definitions.hex_75.hex_8d.Def_ZhangCMISelfComm_Conjectures

namespace ZhangCMISelfComm

/-- L. Zhang, arXiv:1212.5023v2, Section 3 (p. 6): Kim's inequality
`I(A:C|B)_ρ ≥ (1/(2 ln 2)) ‖ρ_ABC − MM†‖₁²` holds for every tripartite state on every
finite-dimensional `H_A ⊗ H_B ⊗ H_C` if and only if `I(A:C|B)_ρ ≥ (1/(2 ln 2)) ‖ρ_ABC − M†M‖₁²`
does ("the validity or non-validity of both inequalities"). -/
theorem kim_symmetry : KimConjecture ↔ KimConjectureAdj := by sorry

end ZhangCMISelfComm
