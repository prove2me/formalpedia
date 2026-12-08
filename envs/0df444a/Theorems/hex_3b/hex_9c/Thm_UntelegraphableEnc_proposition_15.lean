-- Prove2me | Theorems.hex_3b.hex_9c.Thm_UntelegraphableEnc_proposition_15
-- name    : UntelegraphableEnc.proposition_15
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:08:27.997223+00:00
-- url     : https://prove2.me/theorems/3b9cfb34-bd3e-55eb-b895-e8943caa2af6
-- title:
--   Proposition 15 — winning probability of the computational-basis telegraphing attack on Q_{r,n} as a multinomial series
-- statement:
--   **Proposition 15.** The winning probability for the strategy $\mathcal A$ of §6.3 is
--   $$c_{1\to1}(\mathcal Q_{r,n}|\mathcal A)=\sum_{q_1,\dots,q_{n-1}=r}^\infty\binom{q_1+\cdots+q_{n-1}+r}{q_1,\dots,q_{n-1},r}\,n^{-(q_1+\cdots+q_{n-1}+r+1)}$$
--   for all $r\ge1$, $n\ge1$. $\mathcal A$ measures in the computational basis of $\mathbb C^{rn}$ and guesses the smallest $m$ maximising $\langle i|U\sigma_mU^*|i\rangle$; the statement also records that it is a 1-to-1 $n$-message cloning attack over $\mathcal M$. The series of nonnegative terms converges to the value.
--
--   Differences from the source:
--   - encoding: $\sum_{q_1,\dots,q_{n-1}=r}^\infty$ → a sum (`HasSum`) over all $q:\{1,\dots,n-1\}\to\mathbb N$ with the terms having some $q_i<r$ set to $0$; reason: same series of nonnegative terms; `HasSum` asserts convergence to the value
--   - encoding: the multinomial coefficient → $\frac{(q_1+\cdots+q_{n-1}+r)!}{q_1!\cdots q_{n-1}!\,r!}$; reason: its definition
--   - encoding: "the strategy $\mathcal A$ above" → an explicit conjunct that $\mathcal A$ is a valid 1-to-1 $n$-message cloning attack over $\mathcal M$; reason: the paper introduces $\mathcal A$ as a telegraphing attack
--   - encoding: $n\in\mathbb N$ → $n\ge1$; reason: with no message there is no attack
--   - encoding: $r,n\in\mathbb N$ → $r\ge1$; reason: $\sigma_i=\frac1r\sum_j|j\rangle\langle j|$ is undefined at $r=0$; only an undefined case is excluded
-- source:
--   Broadbent, Culf, Rochette, Optimal Untelegraphable Encryption and Implications for Uncloneable Encryption, arXiv:2510.00903v1, Proposition 15, p. 29

import Mathlib
import Definitions.hex_b0.hex_61.Def_UntelegraphableEnc_Attacks

open Matrix MeasureTheory
open scoped ComplexOrder

namespace UntelegraphableEnc

/-- **Proposition 15** (arXiv:2510.00903v1, Proposition 15, p. 29). The winning probability for the
strategy `A` above is
`c_{1→1}(Q_{r,n}|A) = Σ_{q_1,…,q_{n−1}=r}^{∞} C(q_1+⋯+q_{n−1}+r; q_1,…,q_{n−1},r) n^{−(q_1+⋯+q_{n−1}+r+1)}`.

`A` is the telegraphing attack of §6.3 (computational-basis measurement, guess the smallest `m`
maximising `⟨i|Uσ_mU*|i⟩`); the first conjunct records that it is a 1-to-1 `n`-message cloning
attack over `ℳ`. The series is a `HasSum` over `q : Fin (n−1) → ℕ` with the terms with some
`q_i < r` set to `0`. -/
theorem proposition_15 (r n : ℕ) (hr : 1 ≤ r) (hn : 1 ≤ n) :
    IsCloningAttack n measChannels (argmaxAttack r n) ∧
      HasSum (fun q : Fin (n - 1) → ℕ =>
          if ∀ i, r ≤ q i then
            ((∑ i, q i + r).factorial : ℝ) / ((∏ i, ((q i).factorial : ℝ)) * (r.factorial : ℝ)) /
              (n : ℝ) ^ (∑ i, q i + r + 1)
          else 0)
        (cloningProb (argmaxAttack r n)) := by sorry

end UntelegraphableEnc
