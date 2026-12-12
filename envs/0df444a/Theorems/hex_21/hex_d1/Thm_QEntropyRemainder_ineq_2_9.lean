-- Prove2me | Theorems.hex_21.hex_d1.Thm_QEntropyRemainder_ineq_2_9
-- name    : QEntropyRemainder.ineq_2_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:27:26.02369+00:00
-- url     : https://prove2.me/theorems/21d1c09d-be5a-5b82-b36b-c942e12ba226
-- title:
--   Inequality (2.9) — improved Pinsker inequality $D(\rho\|\sigma)\ge-2\ln\operatorname{Tr}[\rho^{1/2}\sigma^{1/2}]$
-- statement:
--   For all density matrices $\rho,\sigma$ on the same finite-dimensional space with $\operatorname{supp}\rho\subseteq\operatorname{supp}\sigma$,
--   $$D(\rho\|\sigma)\ \ge\ -2\ln\operatorname{Tr}\big[\rho^{1/2}\sigma^{1/2}\big].$$
--   No invertibility of $\rho$ or $\sigma$ is assumed.
--
--   Differences from the source:
--   - reading: density matrices on Hilbert spaces H1, H2, … (dimension not stated) → matrices over finite index types (finite-dimensional spaces); reason: the paper works with density matrices, matrix logarithms and Golden–Thompson throughout and its Example is N-dimensional; it states no trace-class or finite-entropy hypothesis that an infinite-dimensional reading would need
--   - encoding: D(ρ‖σ) for all density matrices (value +∞ off support) → hypothesis supp ρ ⊆ supp σ, real-valued D; reason: the hypothesis excludes exactly the cases D(ρ‖σ) = +∞, where the inequality holds trivially
--   - encoding: Tr[ρ^{1/2}σ^{1/2}] (a real number) → real part of trace(√ρ √σ); reason: the trace of a product of two Hermitian matrices is real; same value
-- source:
--   E. A. Carlen, E. H. Lieb, Remainder Terms for Some Quantum Entropy Inequalities, arXiv:1402.3840v2, Inequality (2.9), p. 4

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_5b.hex_e2.Def_QEntropyRemainder_MatrixFunctions
import Definitions.hex_2e.hex_0b.Def_QEntropyRemainder_PartialTrace

open scoped Matrix ComplexOrder

namespace QEntropyRemainder

open QAlgorithms (IsDensityMatrix)

/-- **Inequality (2.9)** (arXiv:1402.3840v2, p. 4), the improved Pinsker inequality of the
abstract. For all density matrices `ρ`, `σ` on the same finite-dimensional space with
`supp ρ ⊆ supp σ` (exactly the case in which `D(ρ‖σ)` is finite):
`D(ρ‖σ) ≥ −2 ln Tr[ρ^{1/2} σ^{1/2}]`.
No invertibility of `ρ` or `σ` is assumed. -/
theorem ineq_2_9 {n : Type*} [Fintype n] [DecidableEq n] (ρ σ : Matrix n n ℂ)
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) (hsupp : SuppLE ρ σ) :
    relEntropy ρ σ ≥ -2 * Real.log (msqrt ρ * msqrt σ).trace.re := by sorry

end QEntropyRemainder
