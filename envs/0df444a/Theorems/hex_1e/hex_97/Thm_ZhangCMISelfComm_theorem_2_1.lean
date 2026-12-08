-- Prove2me | Theorems.hex_1e.hex_97.Thm_ZhangCMISelfComm_theorem_2_1
-- name    : ZhangCMISelfComm.theorem_2_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:27:39.92762+00:00
-- url     : https://prove2.me/theorems/1e97e9e5-14f3-56f9-bcb1-1f7750378763
-- title:
--   Theorem 2.1 — $I(A:C|B)_\rho=0\iff\rho_{ABC}=MM^\dagger\iff\rho_{ABC}=M^\dagger M$
-- statement:
--   Let $\rho=\rho_{ABC}$ be a density matrix on $\mathcal H_A\otimes\mathcal H_B\otimes\mathcal H_C$ (finite-dimensional), and let
--   $$M=(\rho_{AB}^{1/2}\otimes 1_C)(1_A\otimes\rho_B^{-1/2}\otimes 1_C)(1_A\otimes\rho_{BC}^{1/2}),$$
--   with $\rho_B^{-1/2}$ the generalized inverse square root (no invertibility of $\rho_B$ is assumed). Then
--
--   1. $I(A:C|B)_\rho=0$ if and only if $\rho_{ABC}=MM^\dagger$;
--   2. $I(A:C|B)_\rho=0$ if and only if $\rho_{ABC}=M^\dagger M$;
--   3. $MM^\dagger=\rho_{AB}^{1/2}\rho_B^{-1/2}\rho_{BC}\rho_B^{-1/2}\rho_{AB}^{1/2}$ and $M^\dagger M=\rho_{BC}^{1/2}\rho_B^{-1/2}\rho_{AB}\rho_B^{-1/2}\rho_{BC}^{1/2}$ (with identity padding).
--
--   So conditions (i) $I(A:C|B)_\rho=0$, (ii) $\rho_{ABC}=MM^\dagger$ and (iii) $\rho_{ABC}=M^\dagger M$ are equivalent.
--
--   Differences from the source:
--   - encoding: finite-dimensional complex Hilbert spaces H_A, H_B, H_C (p. 1) → finite index types A, B, C : Type; operators are complex matrices indexed by A × (B × C); reason: every finite-dimensional space is ℂ^d for a finite type in Type; register order A, B, C fixed once for the mission
--   - reading: ρ_B^{-1/2} (not defined by the paper when ρ_B is singular) → generalized inverse square root cfc (x ↦ x^(-1/2)): λ^{-1/2} on positive eigenvalues, 0 on the kernel; reason: notation; Theorem 1.1, which the proof invokes, works under supp ρ ⊆ supp σ only, and the statements hold for singular ρ_B with this reading; no invertibility is assumed
--   - encoding: S(ρ) = −Tr(ρ log ρ), base of log not fixed → QAlgorithms.vnEntropy, log base 2 (0 log 0 = 0); reason: a vanishing statement does not depend on the base; base 2 is used mission-wide because of the Section 3 constants
--   - encoding: shorthand ρ_AB^{1/2} ρ_B^{-1/2} ρ_BC ρ_B^{-1/2} ρ_AB^{1/2} (identities omitted) → padAB/padB/padBC: X_AB ⊗ 1_C, 1_A ⊗ X_B ⊗ 1_C, 1_A ⊗ X_BC; reason: the paper's own '≡' convention in the definition of M
-- source:
--   L. Zhang, Conditional mutual information and self-commutator, arXiv:1212.5023v2, Theorem 2.1, p. 4

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_69.hex_0f.Def_ZhangCMISelfComm_CMI
import Definitions.hex_fd.hex_8b.Def_ZhangCMISelfComm_OperatorM
import Definitions.hex_5d.hex_12.Def_ZhangCMISelfComm_selfCommutator

open scoped Matrix

namespace ZhangCMISelfComm

/-- L. Zhang, arXiv:1212.5023v2, Theorem 2.1 (p. 4). For every density matrix `ρ = ρ_ABC` on
`H_A ⊗ H_B ⊗ H_C` (finite dimensional, register order `A × (B × C)`), with
`M = (ρ_AB^{1/2} ⊗ 1_C)(1_A ⊗ ρ_B^{-1/2} ⊗ 1_C)(1_A ⊗ ρ_BC^{1/2})` (generalized inverse square root):
(i) `I(A:C|B)_ρ = 0` iff (ii) `ρ = MM†`; (i) iff (iii) `ρ = M†M`; and
`MM† = ρ_AB^{1/2} ρ_B^{-1/2} ρ_BC ρ_B^{-1/2} ρ_AB^{1/2}`,
`M†M = ρ_BC^{1/2} ρ_B^{-1/2} ρ_AB ρ_B^{-1/2} ρ_BC^{1/2}` (with identity padding). -/
theorem theorem_2_1 {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (ρ : Matrix (A × (B × C)) (A × (B × C)) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ) :
    (cmi ρ = 0 ↔ ρ = opM ρ * (opM ρ)ᴴ) ∧
    (cmi ρ = 0 ↔ ρ = (opM ρ)ᴴ * opM ρ) ∧
    opM ρ * (opM ρ)ᴴ =
      padAB (msqrt (margAB ρ)) * padB (minvsqrt (margB ρ)) * padBC (margBC ρ) *
        padB (minvsqrt (margB ρ)) * padAB (msqrt (margAB ρ)) ∧
    (opM ρ)ᴴ * opM ρ =
      padBC (msqrt (margBC ρ)) * padB (minvsqrt (margB ρ)) * padAB (margAB ρ) *
        padB (minvsqrt (margB ρ)) * padBC (msqrt (margBC ρ)) := by sorry

end ZhangCMISelfComm
