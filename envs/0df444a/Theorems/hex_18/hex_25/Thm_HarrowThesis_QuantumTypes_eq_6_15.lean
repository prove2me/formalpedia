-- Prove2me | Theorems.hex_18.hex_25.Thm_HarrowThesis_QuantumTypes_eq_6_15
-- name    : HarrowThesis.QuantumTypes.eq_6_15
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:14:56.658513+00:00
-- url     : https://prove2.me/theorems/1825df70-852d-513e-95bd-25a62dc6d8c3
-- title:
--   Eq. (6.15): $\binom n\lambda(n+d)^{-d(d-1)/2}\le\dim\mathcal P_\lambda\le\binom n\lambda$
-- statement:
--   For every $\lambda\in\mathcal I_{d,n}$ (partitions of $n$ into at most $d$ parts), the dimension of the Specht module $\mathcal P_\lambda$ (the irrep of $\mathcal S_n$ labelled by $\lambda$) satisfies
--   $$\binom n\lambda(n+d)^{-d(d-1)/2}\le\dim\mathcal P_\lambda\le\binom n\lambda,\qquad\binom n\lambda=\frac{n!}{\lambda_1!\cdots\lambda_d!}.$$
--
--   Differences from the source: none.
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, Eq. (6.15), p. 128

import Mathlib
import Definitions.hex_85.hex_71.Def_HarrowThesis_QuantumTypes_Basic

noncomputable section

open scoped Matrix

namespace HarrowThesis.QuantumTypes

open QAlgorithms.Schur

/-- Harrow, arXiv:quant-ph/0512255v1, Eq. (6.15), p. 128 (§6.2): for every `λ ∈ I_{d,n}`,
`(n choose λ) (n + d)^{−d(d−1)/2} ≤ dim P_λ ≤ (n choose λ)`, where `P_λ` is the Specht module
and `(n choose λ) = n!/(λ₁!⋯λ_d!)`. -/
theorem eq_6_15 {d n : ℕ} (lam : Partition d n) :
    (multinomialOf lam : ℝ) / (n + d : ℝ) ^ (d * (d - 1) / 2) ≤ (dimP lam : ℝ) ∧
      dimP lam ≤ multinomialOf lam := by sorry

end HarrowThesis.QuantumTypes
