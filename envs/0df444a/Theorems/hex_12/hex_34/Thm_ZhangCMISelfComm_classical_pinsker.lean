-- Prove2me | Theorems.hex_12.hex_34.Thm_ZhangCMISelfComm_classical_pinsker
-- name    : ZhangCMISelfComm.classical_pinsker
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:27:38.746388+00:00
-- url     : https://prove2.me/theorems/123474fb-9e7f-542c-9cc8-443c9b3f9833
-- title:
--   Section 3 (Pinsker bound, classical case) — $I(A:C|B)_\rho\ge\frac{1}{2\ln2}\|\rho_{ABC}-MM^\dagger\|_1^2$ for diagonal $\rho_{ABC}$
-- statement:
--   Let $p=\{p_{ijk}\}$ be any joint probability distribution on finite index sets, $\rho_{ABC}=\sum_{i,j,k}p_{ijk}|ijk\rangle\langle ijk|$, and $M$ as in Theorem 2.1. Then, with entropies in bits and $\|\cdot\|_1$ the trace norm,
--   $$I(A:C|B)_\rho\ \ge\ \frac{1}{2\ln2}\,\|\rho_{ABC}-MM^\dagger\|_1^2 .$$
--
--   Differences from the source:
--   - encoding: finite-dimensional complex Hilbert spaces H_A, H_B, H_C (p. 1) → finite index types A, B, C : Type; operators are complex matrices indexed by A × (B × C); reason: every finite-dimensional space is ℂ^d for a finite type in Type; register order A, B, C fixed once for the mission
--   - reading: ρ_B^{-1/2} (not defined by the paper when ρ_B is singular) → generalized inverse square root cfc (x ↦ x^(-1/2)): λ^{-1/2} on positive eigenvalues, 0 on the kernel; reason: notation; Theorem 1.1, which the proof invokes, works under supp ρ ⊆ supp σ only, and the statements hold for singular ρ_B with this reading; no invertibility is assumed
--   - reading: S(ρ) = −Tr(ρ log ρ), base of log not fixed; constants 1/(2 ln 2), 1/(8 ln 2) → entropies in bits (log base 2, 0 log 0 = 0); reason: 1/(2 ln 2) is Pinsker's constant when entropy is measured in bits, as in the quoted (1.5)-(1.6)
-- source:
--   L. Zhang, Conditional mutual information and self-commutator, arXiv:1212.5023v2, Section 3 (Pinsker bound for the classical example), p. 6

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_69.hex_0f.Def_ZhangCMISelfComm_CMI
import Definitions.hex_fd.hex_8b.Def_ZhangCMISelfComm_OperatorM
import Definitions.hex_5d.hex_12.Def_ZhangCMISelfComm_selfCommutator
import Definitions.hex_2b.hex_e2.Def_ZhangCMISelfComm_ClassicalState

open scoped Matrix

namespace ZhangCMISelfComm

/-- L. Zhang, arXiv:1212.5023v2, Section 3 (p. 6), Pinsker's bound in the classical case: for every
joint distribution `p` on finite `A × (B × C)` and `ρ = Σ p_ijk |ijk⟩⟨ijk|`,
`I(A:C|B)_ρ ≥ (1/(2 ln 2)) ‖ρ − MM†‖₁²` (entropy in bits, `‖·‖₁` the trace norm). -/
theorem classical_pinsker {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (p : A × (B × C) → ℝ) (hp : IsJointDistribution p) :
    cmi (classicalState p) ≥ 1 / (2 * Real.log 2) *
      WildeQIT.traceNorm (classicalState p - opM (classicalState p) * (opM (classicalState p))ᴴ) ^ 2 := by sorry

end ZhangCMISelfComm
