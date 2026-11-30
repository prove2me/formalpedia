-- Prove2me | Theorems.hex_31.hex_93.Thm_SubsetSumPartialMatch_SubsetSum_att_scan_overflow_prob
-- name    : SubsetSumPartialMatch.SubsetSum.att_scan_overflow_prob
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:48:58.978805+00:00
-- url     : https://prove2.me/theorems/31938637-b208-4888-b3d3-730f4ab7d7e4
-- title:
--   Markov bound: the bucket scans of one attempt exceed their caps with probability $\le 1/(4n^2)$
-- statement:
--   Let $6\mid n$, $n>0$, $z\in\mathbb Z^n$, $\tau\in\mathbb Z$, a layer $w\le n/6$ and $\ell\in\mathbb N$. Let $p$ be the hash modulus and $q=p/2^{\lfloor\log_2 N_{\mathrm{sum}}\rfloor}$ the window of the instance, and let $\alpha,\beta$ be independent and uniform in $\{0,\dots,p-1\}$.
--
--   Write every left vector as $a=a_1+a_2$ with $a_1\in A_1$, $a_2\in A_2$ (the binary vectors supported on the first, resp. second, halves of the first $n/3+\ell$ coordinates), and every right vector as $b=b_1+b_2$ with $b_1\in B_1$, $b_2\in B_2$ (half-prefixes with entries in $\{-1,0,1\}$ and at most $w$ nonzero prefix entries, plus a half of the binary outside block). A left pair $(a_1,a_2)$ is *scanned* if, with $x_1=\alpha (a_1\cdot z)\bmod p$ and $x_2=(\alpha(a_2\cdot z)+\beta)\bmod p$, the bucket sum $\lfloor x_1/q\rfloor+\lfloor x_2/q\rfloor$ is $\equiv 0$ or $\equiv -1 \pmod{p/q}$; right pairs $(b_1,b_2)$ with exactly $w$ nonzero prefix entries are scanned under the same rule with $x_1=-\alpha(b_1\cdot z)\bmod p$ and $x_2=(\alpha(\tau-b_2\cdot z)+\beta)\bmod p$. Let $S_L,S_R$ be the numbers of scanned left and right pairs. Then
--
--   $$\Pr_{\alpha,\beta}\Bigl[S_L>\Bigl\lfloor \tfrac{16n^2\,2^{n/3+\ell}}{2^{t}}\Bigr\rfloor\ \text{ or }\ S_R>\Bigl\lfloor\tfrac{16n^2\binom{n/3}{w}2^{w}2^{\,n-n/3-\ell}}{2^{t}}\Bigr\rfloor\Bigr]\le\frac1{4n^2},\qquad t=\lfloor\log_2 N_{\mathrm{sum}}\rfloor .$$
--
--   Every surviving pair is scanned (a residue sum lies in $[0,q)$ only if the bucket sum is $0$ or $-1$ modulo $p/q$), so the enumeration of surviving records of Lemma 2.7 may abort as soon as a cap is exceeded, at the price of $1/(4n^2)$ in success probability. The bound follows because, for fixed $\alpha$, $x_2$ is uniform as $\beta$ varies, so each pair is scanned with probability $\le 2q/p$, followed by Markov's inequality.
--
--   **Formalization Note** The scan counts are `scanLeft`, `scanRight` and the caps `capLeft`, `capRight` of the definition file `AttIface`; the probability is `hashProb` over $(\alpha,\beta)\in[0,p)^2$.
-- source:
--   B. Li, L. Ye, Subset Sum via Partial Match, STOC 2027 submission #24, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/24.pdf, proof of Lemma 2.7 (p. 13: half-lists, additivity of keys, interval search) and 'Putting things together' (p. 14: Lemma 2.6, linearity of expectation, Markov's inequality).

import Mathlib
import Definitions.hex_74.hex_41.Def_SubsetSumPartialMatch_SubsetSum_AttIface
namespace SubsetSumPartialMatch.SubsetSum

/-- Markov bound for the abort of one attempt (proof of Theorem 2.2, p. 14, in the bucket form
of Lemma 2.7). For `h_{α,β}` uniform in `H_p`, `p = hashModulus`, `q = hashWindow`, the expected
number of scanned left pairs is at most `2|A| q/p` and of scanned right pairs at most
`2|B| q/p` (given `α`, the residue `(α k₂ + β) mod p` is uniform, so its bucket is uniform in
`[0, p/q)`); hence one of them exceeds its cap `16 n² |A| q/p`, resp. `16 n² |B| q/p`, with
probability at most `1/(4n²)`. -/
theorem att_scan_overflow_prob {n : ℕ} (hn : 6 ∣ n) (hpos : 0 < n) (z : Fin n → ℤ) (τ : ℤ)
    (w ℓ : ℕ) (hw : w ≤ n / 6) :
    hashProb (hashModulus z τ) (fun α β =>
        capLeft n ℓ (Nsum z) < scanLeft z ℓ (hashModulus z τ) (hashWindow z τ) α β ∨
        capRight n ℓ w (Nsum z) < scanRight z τ ℓ w (hashModulus z τ) (hashWindow z τ) α β) ≤
      1 / (4 * (n : ℝ) ^ 2) := by sorry

end SubsetSumPartialMatch.SubsetSum
