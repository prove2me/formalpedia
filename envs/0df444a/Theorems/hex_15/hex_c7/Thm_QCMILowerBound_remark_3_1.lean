-- Prove2me | Theorems.hex_15.hex_c7.Thm_QCMILowerBound_remark_3_1
-- name    : QCMILowerBound.remark_3_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:28:16.421013+00:00
-- url     : https://prove2.me/theorems/15c71928-cb85-59ca-9183-ded39ca14e6b
-- title:
--   Remark 3.1 — classical states: $MM^\dagger=M^\dagger M$ is diagonal, $I(A:C|B)_\rho>0$ is possible, and $I(A:C|B)_\rho\ge\frac12\|\rho_{ABC}-MM^\dagger\|_1^2$
-- statement:
--   Let $\{p_{ijk}\}$ be a joint probability distribution on finite index sets $A\times B\times C$ with every $p_j=\sum_{i,k}p_{ijk}>0$, let $\rho_{ABC}=\sum_{i,j,k}p_{ijk}|ijk\rangle\langle ijk|$, and $M=(\rho_{AB}^{1/2}\otimes1_C)(1_A\otimes\rho_B^{-1/2}\otimes1_C)(1_A\otimes\rho_{BC}^{1/2})$. Then
--
--   1. $MM^\dagger=M^\dagger M=\sum_{i,j,k}\frac{p_{ij}p_{jk}}{p_j}|ijk\rangle\langle ijk|$, so $[M,M^\dagger]=0$;
--   2. $I(A:C|B)_\rho\ge\frac12\|\rho_{ABC}-MM^\dagger\|_1^2$ (natural logarithm, trace norm);
--   3. there is such a classical state (on three qubits) with $[M,M^\dagger]=0$, $\rho_{ABC}\ne MM^\dagger$ and $I(A:C|B)_\rho>0$. So $[M,M^\dagger]=0$ does not imply $I(A:C|B)_\rho=0$, a negative answer to the question of [7].
--
--   Differences from the source:
--   - encoding: finite-dimensional complex Hilbert spaces H_A, H_B, H_C (p. 1) → finite index types A, B, C : Type; operators are complex matrices indexed by A × (B × C); reason: every finite-dimensional space is ℂ^d for a finite type; register order A, B, C fixed once for the mission
--   - encoding: subsystem operators with identity factors suppressed (p. 2: log ρ_AB means log ρ_AB ⊗ 1_C) → padAB X = X ⊗ 1_C, padBC X = 1_A ⊗ X, padB X = 1_A ⊗ X ⊗ 1_C; reason: the paper's own convention made explicit
--   - reading: log, base not fixed by the paper → natural logarithm (Real.log; matrix log by functional calculus; entropies in nats); reason: the proofs pair log with exp (exp(−½ I(A:C|B)) = exp Tr(e^H K), p. 4), so the constants are nats constants
--   - reading: ρ_B^{-1/2} for 'an arbitrary joint probability distribution' {p_ijk} → hypothesis: p_j > 0 for every j (ρ_B invertible); reason: ρ_B^{-1/2} and p_ij p_jk / p_j are printed and are undefined when some p_j = 0
--   - encoding: 'a specific example in which [M, M†] = 0, and ρ_ABC ≠ MM†, i.e. I(A:C|B) > 0' (dimensions unspecified) → ∃ q on Fin 2 × (Fin 2 × Fin 2) with q a distribution, all q_j > 0, MM† = M†M, ρ ≠ MM† and 0 < I(A:C|B); reason: an existence claim; any witness dimension realizes it, and [M, M†] = 0 is MM† = M†M
--   - encoding: ‖·‖₂ Hilbert-Schmidt norm, ‖·‖₁ trace norm → published MomentPolytopes.QuantumFunctionals.frobNorm X = √(Σ|X_ij|²) and WildeQIT.traceNorm X = Re Tr √(X†X); reason: the same norms; the trace of √(X†X) is real, so the real part changes no instance
-- source:
--   L. Zhang, J. Wu, A lower bound of quantum conditional mutual information, arXiv:1403.1424v2, Remark 3.1 (commuting M, M† with I(A : C|B) > 0), p. 7

import Mathlib
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_96.hex_8e.Def_QCMILowerBound_CMI
import Definitions.hex_fb.hex_a5.Def_QCMILowerBound_ClassicalState

open scoped Matrix ComplexOrder

namespace QCMILowerBound

/-- L. Zhang, J. Wu, arXiv:1403.1424v2, Remark 3.1 (p. 7). Let `{p_ijk}` be a joint probability
distribution on finite `A × (B × C)` with every `p_j = Σ_{i,k} p_ijk > 0` (so `ρ_B` is invertible),
`ρ_ABC = Σ p_ijk |ijk⟩⟨ijk|` and `M = ρ_AB^{1/2} ρ_B^{-1/2} ρ_BC^{1/2}` (identities tensored in).
(a) `MM† = M†M = Σ (p_ij p_jk / p_j) |ijk⟩⟨ijk|`, so `[M, M†] = 0`;
(c) `I(A:C|B)_ρ ≥ ½ ‖ρ_ABC − MM†‖₁²` (natural logarithm, trace norm);
(b) there is such a classical state (on three qubits) with `[M, M†] = 0`, `ρ_ABC ≠ MM†` and
`I(A:C|B)_ρ > 0`: `[M, M†] = 0` does not imply `I(A:C|B)_ρ = 0`. -/
theorem remark_3_1 {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (p : A × (B × C) → ℝ) (hp : IsJointDistribution p) (hpB : ∀ j, 0 < pJ p j) :
    (opM (classicalState p) * (opM (classicalState p))ᴴ =
        Matrix.diagonal (fun x => (markovRatio p x : ℂ)) ∧
      (opM (classicalState p))ᴴ * opM (classicalState p) =
        Matrix.diagonal (fun x => (markovRatio p x : ℂ)) ∧
      cmi (classicalState p) ≥ (1 / 2 : ℝ) *
        WildeQIT.traceNorm (classicalState p -
          opM (classicalState p) * (opM (classicalState p))ᴴ) ^ 2) ∧
    ∃ q : Fin 2 × (Fin 2 × Fin 2) → ℝ, IsJointDistribution q ∧ (∀ j, 0 < pJ q j) ∧
      opM (classicalState q) * (opM (classicalState q))ᴴ =
        (opM (classicalState q))ᴴ * opM (classicalState q) ∧
      classicalState q ≠ opM (classicalState q) * (opM (classicalState q))ᴴ ∧
      0 < cmi (classicalState q) := by sorry

end QCMILowerBound
