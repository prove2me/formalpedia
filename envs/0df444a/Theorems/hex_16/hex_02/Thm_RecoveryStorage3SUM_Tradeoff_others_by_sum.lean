-- Prove2me | Theorems.hex_16.hex_02.Thm_RecoveryStorage3SUM_Tradeoff_others_by_sum
-- name    : RecoveryStorage3SUM.Tradeoff.others_by_sum
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:16:17.048136+00:00
-- url     : https://prove2.me/theorems/1602e334-6b3a-5552-a1bb-c6dbde89f5ed
-- title:
--   Lemma 4.6: $|\{x\in M_r: x_1+x_2\ne c\}|=\sum_{s\equiv c,\,s\ne c,\,s\notin C^\star}\mathrm{count}(s)$
-- statement:
--   Decomposition by sum in the proof of Lemma 4.6, Section 4.2, p.12.
--
--   Let $A,B\subseteq\mathbb Z$ be finite, let $C^\star$ be the marked set, let $c$ be the target and $p$ the prime of the run, and write $\mathrm{count}(s)=|\{(a,b)\in A\times B:\ a+b=s\}|$. Then
--
--   $$\bigl|\{(a,b)\in A\times B:\ a+b\notin C^\star,\ a+b\ne c,\ a+b\equiv c\ (\mathrm{mod}\ p)\}\bigr|=\sum_{\substack{s\in A+B,\ s\notin C^\star\\ s\ne c,\ s\equiv c\ (\mathrm{mod}\ p)}}\mathrm{count}(s).$$
--
--   The left side is the part of $M_r$, with $r=c\bmod p$, consisting of pairs whose sum differs from $c$. The identity is the sentence in the proof of Lemma 4.6: "an unmarked value $s\ne c$ contributes $\mathrm{count}(s)$ pairs and only when $s\equiv_p c$". Taking expectations over the prime, with Lemma 2.2 and $\sum_s\mathrm{count}(s)\le n^2$, bounds this part by $O(n^\delta/\log^2 n)$ in expectation.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.2, proof of Lemma 4.6 ('an unmarked value s != c contributes count(s) pairs and only when s = c mod p'), p.12

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

open Pointwise in
/-- Proof of Lemma 4.6, p.12: the pairs of `M_r` (`r = c mod p`) whose sum differs from `c` split
by their sum: an unmarked value `s ≠ c` contributes `count(s)` pairs, and only when `s ≡ c (mod p)`. -/
theorem others_by_sum (A B Cs : Finset ℤ) (p c : ℤ) :
    ((A ×ˢ B).filter (fun x => x.1 + x.2 ∉ Cs ∧ x.1 + x.2 ≠ c ∧ (x.1 + x.2) % p = c % p)).card =
      ∑ s ∈ (A + B).filter (fun s => s ∉ Cs ∧ s ≠ c ∧ s % p = c % p),
        ((A ×ˢ B).filter (fun x => x.1 + x.2 = s)).card := by sorry

end RecoveryStorage3SUM.Tradeoff
