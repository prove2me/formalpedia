-- Prove2me | Theorems.hex_06.hex_38.Thm_SmoothVDCP_lemma_3_11
-- name    : SmoothVDCP.lemma_3_11
-- status  : Proved
-- author  : @agupte
-- created : 2026-12-12T06:45:31.474061+00:00
-- url     : https://prove2.me/theorems/063819a1-76bd-5fc6-94d2-bd8f4bd48969
-- title:
--   Lemma 3.11 — the divisor function is $N^{o(1)}$
-- statement:
--   For every $c>0$ there is a constant $C$ such that every integer $N\ge1$ has at most $C\,N^{c}$ positive divisors:
--   $$\#\{g\ge1: g\mid N\}\ \le\ C\,N^{c}.$$
--   That is, the number of divisors of $N$ is $N^{o(1)}$.
--
--   In the cost analysis this bounds the number of distinct values $\gcd(d,p-1)$, which turns the per-degree costs into the exponents $B^{1+o(1)}$ and $B^{2+o(1)}$.
--
--   **Formalization Note** The $o(1)$ statement is written in its standard explicit form: for each fixed $c>0$, a bound $O(N^c)$.
-- source:
--   A. Gupte, A Quasipolynomial Quantum Algorithm for the Vector Dihedral Coset Problem with Smooth Modulus, arXiv:2611.18857v1 (13 Nov 2026), https://arxiv.org/abs/2611.18857v1, §3.3, Lemma 3.11

import Mathlib

namespace SmoothVDCP

/-- **Lemma 3.11**, arXiv:2611.18857v1, §3.3. The number of positive divisors of `N ≥ 1` is
`N^{o(1)}`: for every constant `c > 0` there is a constant `C` with `#{g ≥ 1 : g ∣ N} ≤ C N^c`
for all `N ≥ 1`. -/
theorem lemma_3_11 :
    ∀ c : ℝ, 0 < c → ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
      ((Nat.divisors N).card : ℝ) ≤ C * (N : ℝ) ^ c := by sorry

end SmoothVDCP
