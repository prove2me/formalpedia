-- Prove2me | Theorems.hex_02.hex_d7.Thm_NSChernoff_theorem_2_2
-- name    : NSChernoff.theorem_2_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:22:24.91249+00:00
-- url     : https://prove2.me/theorems/02d79123-6986-5810-a4e7-6bf02f348139
-- title:
--   Theorem 2.2 (quantum Chernoff lower bound) — liminf (1/n) log Err(Π_n) ≥ inf_{0≤s≤1} log Tr[ρ0^{1−s}ρ1^s] for any sequence of test projections
-- statement:
--   Let $\rho_0,\rho_1$ be two density operators on a finite-dimensional complex Hilbert space $H$. Then any sequence of test projections $\Pi_n\in B(H^{\otimes n})$, $n\in\mathbb N$ (with no tensor-product structure assumed), satisfies
--   $$\liminf_{n\to\infty}\frac1n\log\mathrm{Err}(\Pi_n)\ge\inf_{0\le s\le1}\log\operatorname{Tr}[\rho_0^{1-s}\rho_1^s],$$
--   where $\mathrm{Err}(\Pi_n)=\tfrac12\operatorname{Tr}[\Pi_n\rho_0^{\otimes n}+(1-\Pi_n)\rho_1^{\otimes n}]$.
--
--   Differences from the source:
--   - encoding: H = C^d, B(H^{⊗n}) the d^n × d^n complex matrices, ρ^{⊗n} the n-fold Kronecker power → Matrix ι ι ℂ for an arbitrary finite index type ι; operators on H^{⊗n} are matrices indexed by Fin n → ι, with ρ^{⊗n}(f, g) = ∏_k ρ(f k, g k); reason: every d-dimensional complex Hilbert space is unitarily ℂ^ι with |ι| = d, and (Fin n → ι) indexes the product basis of H^{⊗n}; same instances
--   - encoding: density matrix: complex self-adjoint positive (nonnegative definite) matrix with trace 1 → IsDensityMatrix: Matrix.PosSemidef and trace = 1; reason: PosSemidef includes self-adjointness; same instances
--   - encoding: test projection / projection Π → IsTestProjection: Hermitian and idempotent matrix (orthogonal projection); reason: the paper's projections are orthogonal projections onto subspaces (p. 8); same instances
--   - encoding: Err(Π) = ½ Tr[Π ρ0 + (1 − Π) ρ1] → qErr = ½ · Re Tr[Π σ0 + (1 − Π) σ1]; reason: the trace is real for Hermitian Π and Hermitian σ_i; same values
--   - reading: ρ^{1−s}, ρ^s for s ∈ [0,1] (the paper does not fix ρ^0 for a singular ρ) → functional-calculus power cfc (x ↦ x^t) ρ with Real.rpow, so 0^0 = 1 and ρ^0 = 1 (Â(0) = Â(1) = 1); reason: the same convention as the Appendix's A(0) = A(1) = 1 (p. 11); under the support-projection convention the endpoint values are the one-sided limits of interior values, and Â ≤ 1 on (0,1), so the infimum over [0,1] is the same
--   - encoding: log of an error probability that may vanish; liminf / lim / inf of such logs → EReal-valued logarithm (ENNReal.log, log 0 = −∞), (1/n)·log computed in EReal, liminf/limit/infimum in EReal; reason: the errors vanish when the hypotheses are orthogonal or mutually singular, and the source's bound is then log 0 = −∞; EReal keeps those cases with their intended values; same instances
-- source:
--   arXiv:quant-ph/0607216v2, Theorem 2.2

import Mathlib
import Definitions.hex_56.hex_dc.Def_NSChernoff_Quantum

open Filter

/-!
Theorem 2.2 (quantum Chernoff lower bound) of M. Nussbaum and A. Szkoła,
arXiv:quant-ph/0607216v2, p. 7. `H = ℂ^ι` for an arbitrary finite index type `ι`; operators on
`H^{⊗n}` are matrices indexed by `Fin n → ι`; logarithms are in `EReal` (`log 0 = −∞`).
-/

namespace NSChernoff

/-- Theorem 2.2: for density matrices `ρ0, ρ1` on a finite-dimensional complex Hilbert space and any
sequence of test projections `Π_n` on `H^{⊗n}` (no tensor-product structure assumed),
`liminf_{n → ∞} (1/n) log Err(Π_n) ≥ inf_{0 ≤ s ≤ 1} log Tr[ρ0^{1−s} ρ1^s]`, where
`Err(Π_n) = ½ Tr[Π_n ρ0^{⊗n} + (1 − Π_n) ρ1^{⊗n}]`. -/
theorem theorem_2_2 {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ0 ρ1 : Matrix ι ι ℂ)
    (h0 : IsDensityMatrix ρ0) (h1 : IsDensityMatrix ρ1)
    (proj : ∀ n : ℕ, Matrix (Fin n → ι) (Fin n → ι) ℂ) (hproj : ∀ n, IsTestProjection (proj n)) :
    quantumChernoffExponent ρ0 ρ1 ≤
      liminf (fun n : ℕ =>
        (((n : ℝ)⁻¹ : ℝ) : EReal) * elog (qErr (tensorPow ρ0 n) (tensorPow ρ1 n) (proj n))) atTop := by sorry

end NSChernoff
