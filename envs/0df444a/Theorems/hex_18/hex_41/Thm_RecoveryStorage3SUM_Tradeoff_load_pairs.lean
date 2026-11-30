-- Prove2me | Theorems.hex_18.hex_41.Thm_RecoveryStorage3SUM_Tradeoff_load_pairs
-- name    : RecoveryStorage3SUM.Tradeoff.load_pairs
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:25:09.951823+00:00
-- url     : https://prove2.me/theorems/18416888-3393-5412-9acb-e5538d663f21
-- title:
--   Lemma 4.3: $\sum_r d_r^2$ counts ordered colliding pairs
-- statement:
--   First step of the proof of Lemma 4.3 (load expectation), p.11.
--
--   Let $S$ be a finite set of items, let $g:S\to\beta$ assign each item a label, and let $T$ be a finite set of labels. For $r\in T$ let $d_r=|\{x\in S:g(x)=r\}|$ be the load of $r$. Then
--
--   $$\sum_{r\in T}d_r^2=\bigl|\{(x,x')\in S\times S:\ g(x)=g(x')\in T\}\bigr|.$$
--
--   In Lemma 4.3, $S$ is the set of unmarked pairs $(a,b)$ of one part $A^{(k)}_i\times B$, $g(a,b)=(a+b)\bmod p$, and $T=[p]$. Summed over the parts $i$, this identity shows that $\sum_{i,r}d_{i,r}^2$ counts the ordered pairs $(a,b),(a',b')$ with $a,a'$ in the same part, $a+b\equiv_p a'+b'$, and unmarked sum. The four-case analysis of Lemma 4.3 bounds this count.
--
--   **Formalization Note** The statement is for arbitrary types with decidable equality; the load of $r$ is the cardinality of the fibre of $g$ over $r$.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, proof of Lemma 4.3 (first sentence), p.11

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Proof of Lemma 4.3, p.11: the total squared load `∑_r d_r²`, where `d_r` is the number of
elements of `S` labelled `r`, equals the number of ordered pairs `(x, x')` of elements of `S`
with a common label in `T`. -/
theorem load_pairs {α β : Type} [DecidableEq α] [DecidableEq β] (S : Finset α) (T : Finset β)
    (g : α → β) :
    ∑ r ∈ T, (S.filter (fun x => g x = r)).card ^ 2 =
      ((S ×ˢ S).filter (fun x => g x.1 = g x.2 ∧ g x.1 ∈ T)).card := by sorry

end RecoveryStorage3SUM.Tradeoff
