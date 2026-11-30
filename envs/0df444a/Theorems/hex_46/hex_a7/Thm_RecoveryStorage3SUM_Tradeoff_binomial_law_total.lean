-- Prove2me | Theorems.hex_46.hex_a7.Thm_RecoveryStorage3SUM_Tradeoff_binomial_law_total
-- name    : RecoveryStorage3SUM.Tradeoff.binomial_law_total
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:52:10.9623+00:00
-- url     : https://prove2.me/theorems/46a7f078-4540-5fbe-ad70-329fd9d1a7d8
-- title:
--   Lemma 4.4: $\sum_k\#\{X=k\}=\sum_k\binom Jk|\mathrm{Bad}|^k|S\setminus\mathrm{Bad}|^{J-k}=|S|^J$
-- statement:
--   The binomial law of the number of bad runs is a probability distribution, in counting form. This concerns the proof of Lemma 4.4 (p.11).
--
--   Let $S$ be a finite set of equally likely outcomes of one run, $\mathrm{Bad}\subseteq S$, and for $f\in S^J$ let $X(f)=|\{j<J:\ f_j\in\mathrm{Bad}\}|$. Then
--
--   $$\sum_{k=0}^{J}\bigl|\{f\in S^J:\ X(f)=k\}\bigr|=|S|^J\qquad\text{and}\qquad\sum_{k=0}^{J}\binom Jk\,|\mathrm{Bad}|^k\,|S\setminus\mathrm{Bad}|^{J-k}=|S|^J .$$
--
--   Dividing by $|S|^J$, the binomial probabilities $\Pr[X=k]=\binom Jkq^k(1-q)^{J-k}$, $q=|\mathrm{Bad}|/|S|$, of the number of unclean runs sum to $1$ over $k=0,\dots,J$. Together with the counting form of the binomial law, this fully describes the distribution $\mathrm{Bin}(J,q)$ that the proof of Lemma 4.4 attributes to the number of unclean runs.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, proof of Lemma 4.4 ('Hence the number of clean runs is distributed Bin(J, 1 - O(1/log^2 n))'), p.11; normalization of the binomial law

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- The binomial law of the number of bad runs (proof of Lemma 4.4, p.11) is a probability
distribution, in counting form: for `Bad ⊆ S`, the classes `{f ∈ S^J : X(f) = k}`, `k = 0, …, J`,
together have `|S|^J` elements, and so do the binomial terms
`∑_{k ≤ J} C(J, k) |Bad|^k |S \ Bad|^{J-k} = |S|^J`. -/
theorem binomial_law_total {α : Type} [DecidableEq α] (J : ℕ) (S Bad : Finset α) (hB : Bad ⊆ S) :
    ∑ k ∈ Finset.range (J + 1), ((Fintype.piFinset (fun _ : Fin J => S)).filter
        (fun f => (Finset.univ.filter (fun j => f j ∈ Bad)).card = k)).card = S.card ^ J ∧
      ∑ k ∈ Finset.range (J + 1), J.choose k * (Bad.card ^ k * (S \ Bad).card ^ (J - k)) =
        S.card ^ J := by sorry

end RecoveryStorage3SUM.Tradeoff
