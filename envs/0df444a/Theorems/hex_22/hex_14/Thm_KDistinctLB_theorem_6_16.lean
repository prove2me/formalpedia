-- Prove2me | Theorems.hex_22.hex_14.Thm_KDistinctLB_theorem_6_16
-- name    : KDistinctLB.theorem_6_16
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:15:35.610716+00:00
-- url     : https://prove2.me/theorems/22148745-8944-5f59-a786-07927acb349e
-- title:
--   Theorem 6.16 — $k$-Distinctness lower bound $\Omega(n^{3/4-1/(4(2^k-1))})$
-- statement:
--   Fix $k\ge2$, constants $c_0>0$ and $c_q>0$, and a success probability $\varepsilon\in(0,1]$. There are $c>0$ and $n_0$ such that for all $n\ge n_0$ and every alphabet size $q\ge c_qn^2$ the following holds. Let $\mu_k$ be a partition of $[n]$ with exactly one $k$-block, all other blocks smaller, and at least $c_0n$ blocks of size $\ell$ for every $\ell\in[k-1]$. If a quantum algorithm with $T$ queries outputs the $k$-tuple of equal elements with average success probability at least $\varepsilon$, when the input string is uniformly random among the strings whose partition into equal elements lies in the orbit of $\mu_k$, then
--   $$T\ge c\,n^{\frac34-\frac1{4(2^k-1)}}=c\,n^{\frac{3\cdot2^{k-2}-1}{2^k-1}} .$$
--   Restricting the inputs to one orbit means that the algorithm knows there is exactly one $k$-tuple of equal elements and the number of $\ell$-tuples for every $\ell\in[k-1]$. This matches the known upper bound for $k$-Distinctness.
--
--   Differences from the source:
--   - encoding: the algorithm U_T O_x U_{T-1} ⋯ O_x U_0 applied to |0⟩_A, followed by an orthogonal measurement {Π_ρ} → QueryAlg: unitaries U_t (only U_0,…,U_T are used by a T-query algorithm), an initial unit vector of A, and an orthogonal measurement summing to the identity; reason: U_0 is an arbitrary unitary, so allowing any initial unit vector gives the same set of algorithms; the orthogonal measurement is the paper's own normalisation (p. 11)
--   - encoding: an arbitrary working register W → W an arbitrary finite type; reason: all registers of the model are finite-dimensional
--   - encoding: a partition of [n] into blocks (Definition 4.1) → an equivalence relation Setoid (Fin n); blocks are its classes, ℤ_q^μ is Quotient μ → ZMod q; reason: equivalence relations and partitions correspond bijectively
--   - encoding: O(·) / Ω(·) bounds → explicit constants quantified before n, q, the partition, the algorithm, t and the vectors, depending only on the quantities the statement treats as constants; reason: planning convention for asymptotic statements (BRIEF standing assumptions)
--   - reading: any quantum algorithm solving the search version with constant success probability, given the number of ℓ-tuples in advance → every algorithm with average success probability ≥ ε (ε fixed before c, n₀) on the strict inputs, the partition uniform over the orbit of μ_k; reason: the orbit fixes the number of ℓ-tuples; an average-case hypothesis is weaker than a worst-case one, so this form is at least as strong as the printed theorem
--   - reading: μ_k with one k-block, all other blocks smaller and Ω(n) ℓ-blocks for every ℓ ∈ [k−1] (Section 6.1) → at least c₀ n blocks of each size ℓ ∈ [k−1], c₀ fixed before c and n₀; reason: Ω(n) read as an explicit constant
--   - reading: q = Ω(n²) → q ≥ c_q n² with c_q fixed before c and n₀; reason: Ω read as an explicit constant
-- source:
--   A. Belovs, Tight Quantum Lower Bound for k-Distinctness, arXiv:2604.05133v2, p. 45, Theorem 6.16

import Mathlib
import Definitions.hex_66.hex_c4.Def_KDistinctLB_QueryModel
import Definitions.hex_4e.hex_f5.Def_KDistinctLB_HiddenProblem
import Definitions.hex_98.hex_ca.Def_KDistinctLB_Partitions

open Classical

universe u v w

namespace KDistinctLB

/-- **Theorem 6.16** (k-Distinctness Lower Bound; arXiv:2604.05133v2, p. 45). Fix `k ≥ 2`,
`c₀ > 0`, `c_q > 0` and a success probability `ε ∈ (0, 1]`. There are `c > 0` and `n₀` such that
for all `n ≥ n₀` and `q ≥ c_q n²`: for every partition `μ_k` of `[n]` with exactly one `k`-block,
all other blocks smaller, and at least `c₀ n` blocks of size `ℓ` for every `ℓ ∈ [k−1]`, every
quantum algorithm that finds the `k`-tuple of equal elements with average success probability at
least `ε` on the strict inputs whose partition into equal elements is in the orbit of `μ_k`
(uniform) makes `T ≥ c n^{3/4 − 1/(4(2^k−1))} = c n^{(3·2^{k−2}−1)/(2^k−1)}` queries. -/
theorem theorem_6_16 :
    ∀ (k : ℕ), 2 ≤ k → ∀ (c₀ cq ε : ℝ), 0 < c₀ → 0 < cq → 0 < ε → ε ≤ 1 →
      ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ (q : ℕ) [NeZero q], cq * (n : ℝ) ^ 2 ≤ q →
      ∀ μk : Setoid (Fin n), IsKDistinctPart k μk →
        (∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 1 → c₀ * n ≤ numBlocksOfSize μk ℓ) →
      ∀ (W : Type u) [Fintype W] [DecidableEq W] (A : QueryAlg n q W (KSub n k)) (T : ℕ),
        ε ≤ (kEqOrbitStrict (q := q) k μk).successProb A T →
          c * (n : ℝ) ^ ((3 : ℝ) / 4 - 1 / (4 * ((2 : ℝ) ^ k - 1))) ≤ T := by sorry

end KDistinctLB
