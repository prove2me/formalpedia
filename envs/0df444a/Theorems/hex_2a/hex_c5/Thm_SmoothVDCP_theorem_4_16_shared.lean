-- Prove2me | Theorems.hex_2a.hex_c5.Thm_SmoothVDCP_theorem_4_16_shared
-- name    : SmoothVDCP.theorem_4_16_shared
-- status  : Open
-- author  : @agupte
-- created : 2026-12-12T23:25:17.508003+00:00
-- url     : https://prove2.me/theorems/2ac51dcd-a170-54a9-9059-d5dad8e3157e
-- title:
--   Theorem 4.16 for $\mathbb Z_q^n$ — constant-success vector DCP algorithm with cost polynomial in $n\,q\,M(n,q)$
-- statement:
--   This is the paper's main algorithmic theorem, Theorem 4.16, for the group $G=\mathbb Z_q^n$, in the sample-access circuit model `SmoothVDCP_SampleFamily`.
--
--   There are a uniform sample-access circuit family $F$ and an exponent $K$ such that for all $n\ge1$ and $q>1$, the circuit at $(n,q,0)$ recovers every secret $\mathbf s\in\mathbb Z_q^n$ from independent vector DCP samples with probability at least $2/3$, and its sample complexity and size are both at most
--   $$\bigl(n\,q\,M(n,q)\bigr)^K,$$
--   with
--   $$
--   M(n,q)=\prod_{p\mid q\ \text{prime}}\Bigl(8p\,(n+1)\prod_{d=2}^{p-1}\ell(p,n,d)\Bigr)^{v_p(q)},\qquad
--   \ell(p,r,d)=(r+1)^{g\lceil\log_2(g+1)\rceil}\,g^{\frac{g(g-1)}{2}\lceil\log_2(g+1)\rceil},\quad g=\gcd(d,p-1),
--   $$
--   where $v_p(q)$ is the exponent of $p$ in $q$; so the outer product runs over the prime factors of $q$ with multiplicity, as in the subgroup chain of Corollary 4.18, and $\ell$ is the input count of the Ivanyos–Santha routine (Lemma 4.10).
--
--   This is the algorithm of Algorithm 4.15 with constant success. Repeating it and taking a majority vote (`SmoothVDCP.amplify_majority`) gives any success probability $1-\varepsilon$.
--
--   **Formalization Note** Theorem 4.16 bounds the samples by $O(M)$ and the time by $O(M\cdot\mathrm{poly}(\cdot))$ with success $\Omega(1)$. Here both are bounded by a polynomial in $nqM$, which absorbs the cost of the Ivanyos–Santha routine, of implementing quantum Fourier transforms over $\mathbb Z_q$ with Clifford+T gates to sufficient accuracy, and of the classical bookkeeping. The success probability $2/3$ follows from the Markov truncation in the proof of Theorem 4.16 by aborting at a large enough constant multiple of the expected cost. The parameter $t$ of the family is unused (fixed to $0$).
-- source:
--   A. Gupte, A Quasipolynomial Quantum Algorithm for the Vector Dihedral Coset Problem with Smooth Modulus, arXiv:2611.18857v1 (13 Nov 2026), https://arxiv.org/abs/2611.18857v1, §4.5, Theorem 4.16 (with the chain $A_i=(p_1\cdots p_i)\mathbb Z_q^n$ of Corollary 4.18; success $\Omega(1)$ made $\ge 2/3$ by the Markov truncation in its proof)

import Mathlib
import Definitions.hex_2a.hex_9d.Def_SmoothVDCP_SampleFamily

namespace SmoothVDCP

/-- **Theorem 4.16 for `G = ℤ_q^n`, constant success**, arXiv:2611.18857v1, §4.5 (Theorem 4.16 with the
subgroup chain of Corollary 4.18). There is a uniform sample-access family and an exponent `K` such
that for all `n ≥ 1` and `q > 1`, the circuit at `(n, q, 0)` recovers every secret
`s ∈ ℤ_q^n` with probability at least `2/3`, and its number of samples and its size are at most
`(n · q · M(n,q))^K`, where
`M(n,q) = ∏_{p ∣ q prime} (8 p (n+1) ∏_{d=2}^{p-1} ℓ(p,n,d))^{v_p(q)}` and
`ℓ(p,r,d) = (r+1)^{g⌈log₂(g+1)⌉} g^{(g(g-1)/2)⌈log₂(g+1)⌉}`, `g = gcd(d, p-1)` (Lemma 4.10). -/
theorem theorem_4_16_shared :
    ∃ (F : SampleFamily) (K : ℕ), F.Uniform ∧
      ∀ (n q : ℕ) [NeZero q], 1 ≤ n → 1 < q →
        let M : ℕ := ∏ p ∈ q.primeFactors,
            (8 * p * (n + 1) * ∏ d ∈ Finset.Ico 2 p,
              ((n + 1) ^ (Nat.gcd d (p - 1) * Nat.clog 2 (Nat.gcd d (p - 1) + 1)) *
                Nat.gcd d (p - 1) ^ (Nat.gcd d (p - 1) * (Nat.gcd d (p - 1) - 1) / 2 *
                  Nat.clog 2 (Nat.gcd d (p - 1) + 1)))) ^ q.factorization p
        (∀ s : Fin n → ZMod q, (2 : ℝ) / 3 ≤ F.successProb n q 0 s) ∧
          F.samples n q 0 ≤ (n * q * M) ^ K ∧ F.size n q 0 ≤ (n * q * M) ^ K := by sorry

end SmoothVDCP
