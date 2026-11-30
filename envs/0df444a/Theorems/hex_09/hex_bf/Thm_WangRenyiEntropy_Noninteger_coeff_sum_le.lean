-- Prove2me | Theorems.hex_09.hex_bf.Thm_WangRenyiEntropy_Noninteger_coeff_sum_le
-- name    : WangRenyiEntropy.Noninteger.coeff_sum_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:44:09.335055+00:00
-- url     : https://prove2.me/theorems/09bfedde-0d63-5016-976a-f48e3278e750
-- title:
--   Coefficients of a polynomial bounded on $[0,1]$: $\sum_j|a_j|\le 8^k\max_{[0,1]}|Q|$
-- statement:
--   Let $Q(x)=\sum_{j=0}^k a_jx^j$ be a real polynomial of degree at most $k$ with $|Q(x)|\le B$ for all $x\in[0,1]$. Then
--   $$\sum_{j=0}^{k}|a_j|\le 8^{k}B.$$
--
--   This is [She20, Lemma 2.8] as used in the proof of Lemma 2.2. It follows from Lagrange interpolation at the nodes $i/k$: the absolute coefficient sum of the $i$-th Lagrange basis polynomial is at most $\frac{(2k)!}{k!\,i!\,(k-i)!}$, and summing over $i$ gives $\binom{2k}{k}2^k\le8^k$.
-- source:
--   Qisheng Wang, Settling the Sample Complexity of Rényi Entropy Estimation, STOC 2027 submission #447, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/447.pdf, printed p. 6 (proof of Lemma 2.2, citing A. A. Sherstov, Algorithmic polynomials, SIAM J. Comput. 49 (2020), Lemma 2.8)

import Mathlib

namespace WangRenyiEntropy.Noninteger

theorem coeff_sum_le (k : ℕ) (Q : Polynomial ℝ) (hQ : Q.natDegree ≤ k) (B : ℝ)
    (hB : ∀ x ∈ Set.Icc (0 : ℝ) 1, |Q.eval x| ≤ B) :
    ∑ j ∈ Finset.range (k + 1), |Q.coeff j| ≤ (8 : ℝ) ^ k * B := by sorry

end WangRenyiEntropy.Noninteger
