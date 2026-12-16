-- Prove2me | Theorems.hex_3e.hex_10.Thm_WernerTwoCopy_lemma_6_1
-- name    : WernerTwoCopy.lemma_6_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:18:57.134976+00:00
-- url     : https://prove2.me/theorems/3e10e3f8-dd98-50a7-bb88-44bf2bc84f66
-- title:
--   Lemma 6.1 — Parker–Fillmore: $K$ is unitarily similar to a matrix with constant diagonal $\mathrm{tr}(K)/r$
-- statement:
--   Let $K\in M_r(\mathbb C)$ and $\tau=\mathrm{tr}(K)/r$. Then there is a unitary $Q\in M_r(\mathbb C)$ with
--
--   $$
--   (Q^*KQ)_{ii}=\tau\qquad\text{for every }i\in[r];
--   $$
--
--   equivalently, there is an orthonormal basis $q_1,\dots,q_r$ of $\mathbb C^r$ with $q_i^*Kq_i=\tau$ for every $i$. $K$ is an arbitrary complex matrix, not necessarily normal. This lemma balances the diagonal in the decomposition of Lemma 7.1.
--
--   Differences from the source:
--   - encoding: an orthonormal basis $q_1,\dots,q_r$ of $\mathbb C^r$ → a family of $r$ vectors of $\mathbb C^r$ with $q_i^*q_j=\delta_{ij}$; reason: $r$ orthonormal vectors in $\mathbb C^r$ form a basis
--   - encoding: $K\in M_r(\mathbb C)$ with $r\ge1$ implicit → $r\in\mathbb N$, including $r=0$; reason: at $r=0$ there is no index $i$ and both clauses hold trivially; $\tau$ is undefined only there
-- source:
--   Fraser, Huber, Pozsgay, Vona, On the two-copy distillability of Werner states and a new partial trace inequality, arXiv:2607.24309v1, Lemma 6.1, Eq. (28), p. 6

import Mathlib


open Matrix
open scoped ComplexOrder

namespace WernerTwoCopy

/-- **Lemma 6.1** (Parker–Fillmore constant diagonal form), arXiv:2607.24309v1, p. 6. For every
`K ∈ M_r(ℂ)` and `τ = tr(K)/r` there is a unitary `Q` with `(Q* K Q)_{ii} = τ` for every `i` (28);
equivalently, an orthonormal basis `q_1, …, q_r` of `ℂ^r` with `q_i* K q_i = τ` for every `i`. -/
theorem lemma_6_1 (r : ℕ) (K : Matrix (Fin r) (Fin r) ℂ) :
    (∃ Q ∈ Matrix.unitaryGroup (Fin r) ℂ, ∀ i, (star Q * K * Q) i i = K.trace / r) ∧
    (∃ q : Fin r → Fin r → ℂ,
      (∀ i j, star (q i) ⬝ᵥ q j = if i = j then 1 else 0) ∧
      ∀ i, star (q i) ⬝ᵥ (K *ᵥ q i) = K.trace / r) := by sorry

end WernerTwoCopy
