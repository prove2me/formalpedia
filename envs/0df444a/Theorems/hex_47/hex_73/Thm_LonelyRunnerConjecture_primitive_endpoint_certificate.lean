-- Prove2me | Theorems.hex_47.hex_73.Thm_LonelyRunnerConjecture_primitive_endpoint_certificate
-- name    : LonelyRunnerConjecture.primitive_endpoint_certificate
-- status  : Open
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T23:16:46.92998+00:00
-- url     : https://prove2.me/theorems/4773f2e8-3e62-590f-b9e2-d7e09257c505
-- title:
--   Finite residue certificates for primitive speeds in the remaining high-dimensional cases
-- statement:
--   Let $k\ge13$ and let $0<v_1<\cdots<v_k$ be integers of gcd one. Assume that every integer $d$ from $2$ to $k+1$ divides at least one speed, and that
--   $$\sum_{A\subseteq[k]} \gcd(v_i:i\in A)\le\binom{k+1}{2}^{k-1},$$
--   with the empty gcd equal to zero. The conjectured certificate consists of an index $j$ and an integer $0\le a<v_j$. Set $D=(k+1)v_j$ and $P=(k+1)a+1$. For all $i$, the least nonnegative residue is required to satisfy
--   $$v_j\le Pv_i\bmod D\le k v_j.$$
--
--   This is a finite integer problem for each fixed $k$. Each singleton contributes its speed to the gcd sum, so the displayed bound also bounds each input speed. A certificate supplies the common time $P/D$.
--
--   The restriction to these candidate times is lossless. By periodicity take any feasible time in $[0,1)$. For each speed, its safe interval containing that time starts at $(a_i+1/(k+1))/v_i$ and ends at $(a_i+1-1/(k+1))/v_i$, where $a_i$ is the integer part of its position. The largest of these finitely many left endpoints belongs to all the intervals. It is a candidate of the stated form. The assertion that a candidate succeeds for every admissible tuple above remains open.
-- source:
--   Open subproblem of the Lonely Runner Conjecture. The primitive gcd-sum cutoff is the complementary range in R. D. Malikiosis, F. Santos and M. Schymura, Linearly-exponential checking is enough for the Lonely Runner Conjecture and some of its variants, Theorem A, https://arxiv.org/html/2411.06903v2#S1. The small-denominator exclusion is the argument of M. Rosenfeld, The lonely runner conjecture holds for eight runners, Lemma 4, https://arxiv.org/html/2509.14111v2#S3. The specific left-endpoint residue certificate is derived here from the safe intervals as explained above. The uniform high-dimensional certificate is proposed as an open problem.

import Mathlib

namespace LonelyRunnerConjecture

theorem primitive_endpoint_certificate (k : ℕ) (hk : 13 ≤ k)
    (v : Fin k → ℕ) (hpos : ∀ i, 0 < v i) (horder : StrictMono v)
    (hgcd : Finset.univ.gcd v = 1)
    (hsum : (∑ A ∈ (Finset.univ : Finset (Fin k)).powerset, A.gcd v) ≤
      Nat.choose (k + 1) 2 ^ (k - 1))
    (hdiv : ∀ d : ℕ, 2 ≤ d → d ≤ k + 1 → ∃ i, d ∣ v i) :
    ∃ j : Fin k, ∃ a : Fin (v j), ∀ i : Fin k,
      let r := (((k + 1) * a.val + 1) * v i) % ((k + 1) * v j)
      v j ≤ r ∧ r ≤ k * v j := by sorry

end LonelyRunnerConjecture
