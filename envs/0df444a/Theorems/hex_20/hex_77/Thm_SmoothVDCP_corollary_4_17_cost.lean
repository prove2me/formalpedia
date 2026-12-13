-- Prove2me | Theorems.hex_20.hex_77.Thm_SmoothVDCP_corollary_4_17_cost
-- name    : SmoothVDCP.corollary_4_17_cost
-- status  : Proved
-- author  : @agupte
-- created : 2026-12-12T23:25:20.00421+00:00
-- url     : https://prove2.me/theorems/20774b7b-fdb7-5b4d-aa3c-e8d03abeef77
-- title:
--   Cost bound $n\,q\,M(n,q)\le n^{CB^{1+c}\ln q}B^{CB^{2+c}\ln q}$ for $B$-smooth $q$
-- statement:
--   For every $c>0$ there is $C>0$ such that for all $n\ge1$, $q>1$ and $B$ with $q$ $B$-smooth (every prime factor of $q$ is at most $B$),
--   $$n\,q\,M(n,q)\ \le\ n^{C B^{1+c}\ln q}\;B^{C B^{2+c}\ln q},$$
--   with
--   $$
--   M(n,q)=\prod_{p\mid q\ \text{prime}}\Bigl(8p\,(n+1)\prod_{d=2}^{p-1}\ell(p,n,d)\Bigr)^{v_p(q)},\qquad
--   \ell(p,r,d)=(r+1)^{g\lceil\log_2(g+1)\rceil}\,g^{\frac{g(g-1)}{2}\lceil\log_2(g+1)\rceil},\quad g=\gcd(d,p-1),
--   $$
--   where $v_p(q)$ is the exponent of $p$ in $q$; so the outer product runs over the prime factors of $q$ with multiplicity, as in the subgroup chain of Corollary 4.18, and $\ell$ is the input count of the Ivanyos–Santha routine (Lemma 4.10).
--
--   This is the arithmetic that turns the cost of Theorem 4.16 into the bound of Corollary 4.18: for each prime $p\le B$, grouping the degrees $d$ by $g=\gcd(d,p-1)$ and using that $p-1$ has $p^{o(1)}$ divisors (Lemma 3.11) gives $\prod_{d=2}^{p-1}\ell(p,n,d)\le(n+1)^{O(p^{1+o(1)})}p^{O(p^{2+o(1)})}$, and $q$ has at most $\log_2q$ prime factors with multiplicity.
--
--   **Formalization Note** The $O(\cdot)$ and $o(1)$ are written explicitly: for each $c>0$, one constant $C$. It is a purely number-theoretic statement.
-- source:
--   A. Gupte, A Quasipolynomial Quantum Algorithm for the Vector Dihedral Coset Problem with Smooth Modulus, arXiv:2611.18857v1 (13 Nov 2026), https://arxiv.org/abs/2611.18857v1, §4.5, proofs of Corollary 4.17 (bound on $\prod_{d=2}^{p-1}\ell(p,r,d)$ via Lemma 3.11) and Corollary 4.18

import Mathlib
import Definitions.hex_9a.hex_53.Def_SmoothVDCP_Circuits

namespace SmoothVDCP

/-- **The cost bound of Corollaries 4.17 and 4.18**, arXiv:2611.18857v1, §4.5. For every `c > 0`
there is `C > 0` such that for all `n ≥ 1`, `q > 1` and `B` with `q` `B`-smooth,
`n · q · M(n,q) ≤ n^{C B^{1+c} ln q} · B^{C B^{2+c} ln q}`, where
`M(n,q) = ∏_{p ∣ q prime} (8 p (n+1) ∏_{d=2}^{p-1} ℓ(p,n,d))^{v_p(q)}` and
`ℓ(p,r,d) = (r+1)^{g⌈log₂(g+1)⌉} g^{(g(g-1)/2)⌈log₂(g+1)⌉}`, `g = gcd(d, p-1)`. -/
theorem corollary_4_17_cost :
    ∀ c : ℝ, 0 < c → ∃ C : ℝ, 0 < C ∧
      ∀ (n q B : ℕ), 1 ≤ n → 1 < q → IsSmooth B q →
        let M : ℕ := ∏ p ∈ q.primeFactors,
            (8 * p * (n + 1) * ∏ d ∈ Finset.Ico 2 p,
              ((n + 1) ^ (Nat.gcd d (p - 1) * Nat.clog 2 (Nat.gcd d (p - 1) + 1)) *
                Nat.gcd d (p - 1) ^ (Nat.gcd d (p - 1) * (Nat.gcd d (p - 1) - 1) / 2 *
                  Nat.clog 2 (Nat.gcd d (p - 1) + 1)))) ^ q.factorization p
        ((n * q * M : ℕ) : ℝ) ≤
          (n : ℝ) ^ (C * (B : ℝ) ^ (1 + c) * Real.log q) *
            (B : ℝ) ^ (C * (B : ℝ) ^ (2 + c) * Real.log q) := by sorry

end SmoothVDCP
