-- Prove2me | Theorems.hex_07.hex_8a.Thm_RecoveryStorage3SUM_Tradeoff_four_cases
-- name    : RecoveryStorage3SUM.Tradeoff.four_cases
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:56:41.070153+00:00
-- url     : https://prove2.me/theorems/078abb6c-d64a-56cb-8538-704fd797ab36
-- title:
--   Lemma 4.3: the four cases ($a=a'$?, $a+b=a'+b'$?) partition the ordered pairs
-- statement:
--   The four-case split of the ordered pairs, from the proof of Lemma 4.3, Section 4.1, p.11.
--
--   Let $S$ be a finite set of ordered pairs $((a,b),(a',b'))$ of integer pairs. Then
--
--   $$|S|=N_1+N_2+N_3+N_4,$$
--
--   where $N_k$ is the number of elements of $S$ in case $k$:
--
--   1. $a=a'$ and $a+b=a'+b'$;
--   2. $a\ne a'$ and $a+b=a'+b'$;
--   3. $a=a'$ and $a+b\ne a'+b'$;
--   4. $a\ne a'$ and $a+b\ne a'+b'$.
--
--   In Lemma 4.3, $S$ is the set of ordered pairs counted by $\sum_{i,r}d_{i,r}^2$. The four cases are bounded separately, by $n^2$, $n^2/3$, $n^2/3$ and $n^2/3$, and the split shows that these bounds add up to a bound of $2n^2$ on the total.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, proof of Lemma 4.3 ('There are four cases' ... 'Summing the four cases, the total is at most 2n^2'), p.11

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Proof of Lemma 4.3, "There are four cases", p.11: every finite set `S` of ordered pairs
`((a,b),(a',b'))` splits into the four disjoint cases according to whether `a = a'` and whether
`a + b = a' + b'`, so `|S|` is the sum of the four case counts. -/
theorem four_cases (S : Finset ((ℤ × ℤ) × (ℤ × ℤ))) :
    S.card =
      (S.filter (fun x => x.1.1 = x.2.1 ∧ x.1.1 + x.1.2 = x.2.1 + x.2.2)).card +
      (S.filter (fun x => x.1.1 ≠ x.2.1 ∧ x.1.1 + x.1.2 = x.2.1 + x.2.2)).card +
      (S.filter (fun x => x.1.1 = x.2.1 ∧ x.1.1 + x.1.2 ≠ x.2.1 + x.2.2)).card +
      (S.filter (fun x => x.1.1 ≠ x.2.1 ∧ x.1.1 + x.1.2 ≠ x.2.1 + x.2.2)).card := by sorry

end RecoveryStorage3SUM.Tradeoff
