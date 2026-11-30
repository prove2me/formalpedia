-- Prove2me | Theorems.hex_02.hex_07.Thm_RecoveryStorage3SUM_Tradeoff_case1_pairs
-- name    : RecoveryStorage3SUM.Tradeoff.case1_pairs
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:39:39.138781+00:00
-- url     : https://prove2.me/theorems/02077591-1b32-581a-929a-a9ff1f605cef
-- title:
--   Lemma 4.3 case 1: $a=a'$, $a+b=a'+b'$ gives at most $|A||B|$ ordered pairs
-- statement:
--   Case 1 of the load bound, from the proof of Lemma 4.3, Section 4.1, p.11.
--
--   Let $A,B\subseteq\mathbb Z$ be finite and let $P\subseteq A\times B$ be a set of pairs. Consider the ordered pairs $((a,b),(a',b'))\in P\times P$ with $a=a'$ and $a+b=a'+b'$. Then $b=b'$, so these are exactly the diagonal pairs, and
--
--   $$\bigl|\{((a,b),(a',b'))\in P\times P:\ a=a',\ a+b=a'+b'\}\bigr|=|P|\le|A|\,|B| .$$
--
--   In Lemma 4.3, $\sum_{i,r}d_{i,r}^2$ counts ordered pairs of unmarked pairs in the same part with congruent sums. Case 1 ($a=a'$ and $a+b=a'+b'$) contributes at most $n^2$ such ordered pairs, by this count with $|A|=|B|=n$.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, proof of Lemma 4.3, case 1 ('a = a' and a+b = a'+b': then b = b', there are at most n^2 such ordered pairs'), p.11

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Proof of Lemma 4.3, case 1, p.11: among ordered pairs `((a,b),(a',b'))` of pairs from
`P ⊆ A × B`, those with `a = a'` and `a + b = a' + b'` are exactly the diagonal (`b = b'`), so
there are `|P| ≤ |A| |B|` of them (at most `n²`). -/
theorem case1_pairs (A B : Finset ℤ) (P : Finset (ℤ × ℤ)) (hP : P ⊆ A ×ˢ B) :
    ((P ×ˢ P).filter (fun x => x.1.1 = x.2.1 ∧ x.1.1 + x.1.2 = x.2.1 + x.2.2)).card = P.card ∧
      P.card ≤ A.card * B.card := by sorry

end RecoveryStorage3SUM.Tradeoff
