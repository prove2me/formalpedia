-- Prove2me | Theorems.hex_0d.hex_34.Thm_QCMILowerBound_corollary_2_2
-- name    : QCMILowerBound.corollary_2_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:28:10.633907+00:00
-- url     : https://prove2.me/theorems/0d34b6e8-e385-5aa3-8f76-7e774639f57c
-- title:
--   Corollary 2.2 — $I(A:C|B)_\rho\ge\frac14\|\rho_{ABC}-\exp(\log\rho_{AB}+\log\rho_{BC}-\log\rho_B)\|_1^2$
-- statement:
--   Let $\rho=\rho_{ABC}$ be a density matrix on $\mathcal H_A\otimes\mathcal H_B\otimes\mathcal H_C$ (finite-dimensional) whose marginals $\rho_{AB}$ and $\rho_{BC}$ are positive definite. Then
--   $$I(A:C|B)_\rho\ \ge\ \frac14\,\big\|\rho_{ABC}-\exp(\log\rho_{AB}+\log\rho_{BC}-\log\rho_B)\big\|_1^2,\qquad(2.4)$$
--   with the natural logarithm, identities tensored onto the subsystem operators, and $\|\cdot\|_1$ the trace norm.
--
--   Differences from the source:
--   - encoding: finite-dimensional complex Hilbert spaces H_A, H_B, H_C (p. 1) → finite index types A, B, C : Type; operators are complex matrices indexed by A × (B × C); reason: every finite-dimensional space is ℂ^d for a finite type; register order A, B, C fixed once for the mission
--   - encoding: subsystem operators with identity factors suppressed (p. 2: log ρ_AB means log ρ_AB ⊗ 1_C) → padAB X = X ⊗ 1_C, padBC X = 1_A ⊗ X, padB X = 1_A ⊗ X ⊗ 1_C; reason: the paper's own convention made explicit
--   - reading: log, base not fixed by the paper → natural logarithm (Real.log; matrix log by functional calculus; entropies in nats); reason: the proofs pair log with exp (exp(−½ I(A:C|B)) = exp Tr(e^H K), p. 4), so the constants are nats constants
--   - reading: 'for a tripartite state ρ_ABC', with log ρ_AB, log ρ_BC, log ρ_B printed (undefined for singular marginals) → hypotheses: ρ_AB and ρ_BC positive definite (then ρ_B is positive definite); reason: the widest domain on which every printed logarithm is defined; no printed logarithm is evaluated at a singular matrix
--   - generalization: the proof works with invertible ρ_ABC (H = log ρ_ABC with Tr e^H = 1, p. 4) → ρ_ABC any density matrix with ρ_AB, ρ_BC positive definite; ρ_ABC may be singular (S(ρ_ABC) with 0 log 0 = 0); reason: specializes to every invertible ρ_ABC; still true for singular ρ_ABC because −2 log Tr(√ρ √Y) ≤ Tr ρ log ρ − Tr ρ log Y holds for every state ρ and positive definite Y, and the right side is I(A:C|B) for log Y = log ρ_AB + log ρ_BC − log ρ_B
--   - encoding: ‖·‖₂ Hilbert-Schmidt norm, ‖·‖₁ trace norm → published MomentPolytopes.QuantumFunctionals.frobNorm X = √(Σ|X_ij|²) and WildeQIT.traceNorm X = Re Tr √(X†X); reason: the same norms; the trace of √(X†X) is real, so the real part changes no instance
-- source:
--   L. Zhang, J. Wu, A lower bound of quantum conditional mutual information, arXiv:1403.1424v2, Corollary 2.2, p. 5

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_6a.hex_d0.Def_MomentPolytopes_QuantumFunctionals_Spectra
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_96.hex_8e.Def_QCMILowerBound_CMI

open scoped Matrix ComplexOrder

namespace QCMILowerBound

/-- L. Zhang, J. Wu, arXiv:1403.1424v2, Corollary 2.2, Eq. (2.4) (p. 5). For every density matrix
`ρ = ρ_ABC` (register order `A × (B × C)`) whose marginals `ρ_AB`, `ρ_BC` are positive definite,
`I(A:C|B)_ρ ≥ ¼ ‖ρ_ABC − exp(log ρ_AB + log ρ_BC − log ρ_B)‖₁²`
(natural logarithm, identities tensored in, `‖·‖₁` the trace norm). -/
theorem corollary_2_2 {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (ρ : Matrix (A × (B × C)) (A × (B × C)) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ)
    (hAB : (margAB ρ).PosDef) (hBC : (margBC ρ).PosDef) :
    cmi ρ ≥ (1 / 4 : ℝ) * WildeQIT.traceNorm (ρ - mexp (padAB (mlog (margAB ρ)) +
      padBC (mlog (margBC ρ)) - padB (mlog (margB ρ)))) ^ 2 := by sorry

end QCMILowerBound
