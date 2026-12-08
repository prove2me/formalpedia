-- Prove2me | Theorems.hex_15.hex_f8.Thm_ProductStateApprox_lemma_18_5
-- name    : ProductStateApprox.lemma_18_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:52:38.984903+00:00
-- url     : https://prove2.me/theorems/15f81b72-b172-5c47-992a-b25f1b531e1d
-- title:
--   Lemma 18, part 5 (Pinsker's Inequality) — $I(Q_1:\dots:Q_k)\ge\frac12\|\rho-\rho^{Q_1}\otimes\dots\otimes\rho^{Q_k}\|_1^2$
-- statement:
--   For every state $\rho$ on $Q_1\otimes\dots\otimes Q_k$ ($k\ge1$),
--   $$I(Q_1:\dots:Q_k)_\rho\ge\tfrac12\big\|\rho^{Q_1\dots Q_k}-\rho^{Q_1}\otimes\dots\otimes\rho^{Q_k}\big\|_1^2,$$
--   with the multipartite mutual information (23) in nats.
--
--   Differences from the source:
--   - encoding: systems Q1, …, Qk (k ≥ 1) → sites indexed by a nonempty finite type V with local spaces ℂ^{Q v}; reason: any nonempty finite index set is a relabelling of [k], k ≥ 1
-- source:
--   F. G. S. L. Brandão, A. W. Harrow, Product-state Approximations to Quantum Ground States, arXiv:1310.0017v2, Lemma 18, part 5 (Pinsker's Inequality), p. 19

import Mathlib
import Definitions.hex_f7.hex_e1.Def_ProductStateApprox_Quantum

open Matrix
open scoped ComplexOrder

namespace ProductStateApprox

/-- Lemma 18, part 5 (Pinsker's Inequality), Eq. (29), p. 19: for every state `ρ` on
`Q_1 ⊗ ⋯ ⊗ Q_k` (`k ≥ 1` sites), `I(Q_1 : … : Q_k)_ρ ≥ ½ ‖ρ − ρ^{Q_1} ⊗ ⋯ ⊗ ρ^{Q_k}‖₁²`, with the
multipartite mutual information (23) in nats. -/
theorem lemma_18_5 {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {Q : V → Type}
    [∀ v, Fintype (Q v)] [∀ v, DecidableEq (Q v)]
    (ρ : Matrix (∀ v, Q v) (∀ v, Q v) ℂ) (hρ : IsState ρ) :
    (1 / 2 : ℝ) * traceNorm (ρ - piTensor (fun v => siteMarg ρ v)) ^ 2 ≤ multiMI ρ := by sorry

end ProductStateApprox
