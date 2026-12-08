-- Prove2me | Theorems.hex_32.hex_a7.Thm_NestedCollisionTS_theorem_7_1
-- name    : NestedCollisionTS.theorem_7_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:10:39.597583+00:00
-- url     : https://prove2.me/theorems/32a72a0c-ff7a-521f-b838-27fef22decc8
-- title:
--   Theorem 7.1 — classical: K same-sum ℓ-tuples among the queried points has probability O(T^ℓ/(K^{1/ℓ}N))^{K^{1/ℓ}}
-- statement:
--   **Theorem 7.1** (arXiv:2602.23763v3, p. 28). Let $H:[M]\to[N]$ be a random oracle with $M$ a sufficiently large polynomial of $N$, and let $K=\Omega(\log N)^\ell$. For every classical algorithm with $T=\Omega(K)$ queries, the probability that there are $K$ distinct $\ell$-tuples of queried points with the same sum is at most $O\big(T^\ell/(K^{1/\ell}N)\big)^{K^{1/\ell}}$.
--
--   Lean: $\ell\ge1$ and $c_K,c_T,c_M>0$ are fixed first. Then there are $C$, $a$ and $N_*$ such that the bound $(C\,T^\ell/(K^{1/\ell}N))^{K^{1/\ell}}$ holds whenever $N\ge N_*$, $N^a\le M\le N^{c_M}$, $K\ge c_K(\log N)^\ell$ and $T\ge c_T K$, for every randomized adaptive algorithm making $T$ queries.
--
--   Differences from the source:
--   - encoding: "M sufficiently large polynomial in N", "K = Ω(log N)^ℓ", "T = Ω(K)" and the O of the bound → ∀ c_K c_T c_M, ∃ C a N_*: N^a ≤ M ≤ N^{c_M}, K ≥ c_K (log N)^ℓ, T ≥ c_T K; the constant C inside the power; reason: standing asymptotic convention of the plan (BRIEF standing assumption 1)
--   - reading: "distinct ℓ-tuples" (Sections 7-9) → valid tuples x₁ < ⋯ < x_ℓ (Definition 6.1), i.e. ℓ-subsets; reason: Lemma 6.3 counts (T choose ℓ) tuples of queried points; Definition 6.1 calls these valid tuples
--   - encoding: classical algorithm with T queries → a randomized (finite seed distribution), adaptive query strategy making T queries to H; reason: an unbounded classical algorithm is a distribution over deterministic decision trees
-- source:
--   Hao, Huang, Liu, On the Need for (Quantum) Memory with Short Outputs, arXiv:2602.23763v3, Theorem 7.1, p. 28

import Mathlib
import Definitions.hex_72.hex_d2.Def_NestedCollisionTS_Basic
import Definitions.hex_70.hex_c3.Def_NestedCollisionTS_Models

set_option autoImplicit false

open NestedCollisionTS

namespace NestedCollisionTS

/-- **Theorem 7.1** (arXiv:2602.23763v3, p. 28). Let `H : [M] → [N]` be a random oracle with
sufficiently large polynomial `M` in `N` and let `K = Ω(log N)^ℓ`. For any classical algorithm with
`T = Ω(K)` oracle queries, the probability that there are `K` distinct `ℓ`-tuples consisting only
of queried points with the same sum is at most `O(T^ℓ / (K^{1/ℓ} N))^{K^{1/ℓ}}`.

Reading (standing assumption 1): `ℓ ≥ 1` fixed; for all `c_K, c_T, c_M > 0` there are `C > 0`, an
exponent `a` and `N_*` such that for `N ≥ N_*`, `N^a ≤ M ≤ N^{c_M}`, `K ≥ c_K (log N)^ℓ`,
`T ≥ c_T K` and every classical algorithm making `T` queries (randomized, adaptive, unbounded
memory) the probability is at most `(C T^ℓ / (K^{1/ℓ} N))^{K^{1/ℓ}}`. Tuples are valid
(`x₁ < ⋯ < x_ℓ`). -/
theorem theorem_7_1 (l : ℕ) (hl : 1 ≤ l) (cK cT cM : ℝ) (hcK : 0 < cK) (hcT : 0 < cT)
    (hcM : 0 < cM) :
    ∃ C : ℝ, 0 < C ∧ ∃ a : ℝ, ∃ Nstar : ℕ, ∀ (N M K T : ℕ) [NeZero N], Nstar ≤ N →
      (N : ℝ) ^ a ≤ M → (M : ℝ) ≤ (N : ℝ) ^ cM →
      cK * Real.log N ^ l ≤ K → cT * K ≤ T →
      ∀ A : HQueryAlg M N l T,
        avg (fun H : Fin M → Fin N => ∑ ω, A.μ ω *
          (if ∃ y : Fin N, K ≤ countSumIn H
              (Finset.univ.filter fun x : Tup M l => ∀ i, x i ∈ A.queried H ω) y
            then 1 else 0)) ≤
          (C * (T : ℝ) ^ l / ((K : ℝ) ^ ((1 : ℝ) / l) * N)) ^ ((K : ℝ) ^ ((1 : ℝ) / l)) := by sorry

end NestedCollisionTS
