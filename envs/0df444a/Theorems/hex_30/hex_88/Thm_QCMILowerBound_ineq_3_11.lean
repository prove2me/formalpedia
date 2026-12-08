-- Prove2me | Theorems.hex_30.hex_88.Thm_QCMILowerBound_ineq_3_11
-- name    : QCMILowerBound.ineq_3_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:28:22.355474+00:00
-- url     : https://prove2.me/theorems/30887738-5cd8-565f-86f1-335a672d7970
-- title:
--   Inequality (3.11) — $F(\rho,\sigma)\ge\operatorname{Tr}(\sqrt\rho)\exp\big(-\frac12S(\rho)-\frac12H(\lambda^\downarrow(\rho)\|\lambda^\uparrow(\sigma))\big)$
-- statement:
--   For all non-singular (positive definite) density matrices $\rho,\sigma$ on $\mathbb C^n$,
--   $$F(\rho,\sigma)\ \ge\ \operatorname{Tr}(\sqrt\rho)\exp\Big(-\frac12S(\rho)-\frac12H\big(\lambda^\downarrow(\rho)\,\|\,\lambda^\uparrow(\sigma)\big)\Big),\qquad(3.11)$$
--   where $F(\rho,\sigma)=\operatorname{Tr}|\sqrt\rho\sqrt\sigma|$ is the (root) fidelity, $S$ the von Neumann entropy in nats, $\lambda^\downarrow(\rho)$ the eigenvalues of $\rho$ in decreasing order, $\lambda^\uparrow(\sigma)$ the eigenvalues of $\sigma$ in increasing order (paired index by index), and $H(p\|q)=\sum_jp_j\log(p_j/q_j)$.
--
--   Differences from the source:
--   - encoding: a finite-dimensional complex Hilbert space H (p. 1) → ℂ^n, matrices indexed by Fin n; reason: every finite-dimensional space is ℂ^n; the eigenvalue lists need an ordered index set
--   - reading: F(ρ, σ), notation of [25] → root fidelity Tr|√ρ √σ| = ‖√ρ √σ‖₁; reason: [25]'s fidelity, the one with F = Tr exp(log √ρ + U log √σ U†) used on p. 9; the squared fidelity would make (3.11) false for near-pure ρ
--   - reading: log, base not fixed by the paper → natural logarithm (Real.log; matrix log by functional calculus; entropies in nats); reason: the proofs pair log with exp (exp(−½ I(A:C|B)) = exp Tr(e^H K), p. 4), so the constants are nats constants
--   - encoding: λ↓(ρ), λ↑(σ) probability vectors of eigenvalues in decreasing / increasing order → published spec (eigenvalues₀, nonincreasing) and its reversal j ↦ spec σ (Fin.rev j); reason: the same vectors; ρ, σ positive definite so both are Hermitian
--   - encoding: H(·‖·) 'relative entropy between probability distributions' → klDiv p q = Σ_j p_j log(p_j / q_j); reason: all entries are positive here, so no 0 log 0 or division convention enters
-- source:
--   L. Zhang, J. Wu, A lower bound of quantum conditional mutual information, arXiv:1403.1424v2, Inequality (3.11), p. 9

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_93.hex_bf.Def_QCMILowerBound_MatrixFunctions
import Definitions.hex_35.hex_7c.Def_QCMILowerBound_Fidelity

open scoped Matrix ComplexOrder

namespace QCMILowerBound

/-- L. Zhang, J. Wu, arXiv:1403.1424v2, Inequality (3.11) (Remark 3.3, p. 9). For all non-singular
(positive definite) density matrices `ρ`, `σ` on `ℂ^n`,
`F(ρ, σ) ≥ Tr(√ρ) exp(−½ S(ρ) − ½ H(λ↓(ρ) ‖ λ↑(σ)))`,
with `F(ρ, σ) = Tr|√ρ √σ|` the root fidelity, `S` the von Neumann entropy (nats), `λ↓(ρ)` the
eigenvalues of `ρ` in decreasing order, `λ↑(σ)` those of `σ` in increasing order, paired index by
index, and `H(p‖q) = Σ_j p_j log(p_j / q_j)`. -/
theorem ineq_3_11 {n : ℕ} (ρ σ : Matrix (Fin n) (Fin n) ℂ)
    (hρ : QAlgorithms.IsDensityMatrix ρ) (hσ : QAlgorithms.IsDensityMatrix σ)
    (hρpd : ρ.PosDef) (hσpd : σ.PosDef) :
    rootFidelity ρ σ ≥ (msqrt ρ).trace.re *
      Real.exp (-(1 / 2 : ℝ) * entropy ρ - (1 / 2 : ℝ) * klDiv (eigDesc ρ) (eigAsc σ)) := by sorry

end QCMILowerBound
