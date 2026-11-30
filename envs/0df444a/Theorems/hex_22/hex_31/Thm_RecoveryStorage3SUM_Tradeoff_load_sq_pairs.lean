-- Prove2me | Theorems.hex_22.hex_31.Thm_RecoveryStorage3SUM_Tradeoff_load_sq_pairs
-- name    : RecoveryStorage3SUM.Tradeoff.load_sq_pairs
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:38:54.479137+00:00
-- url     : https://prove2.me/theorems/223111a4-da0c-4047-a08f-d2e609c2d1f9
-- title:
--   Lemma 4.3: $\sum_{i,r}d_{i,r}^2$ counts same-part congruent ordered pairs
-- statement:
--   The sum of squared loads counts ordered pairs of unmarked pairs, from the first sentence of the proof of Lemma 4.3, Section 4.1, p.11.
--
--   Let $U\subseteq\mathbb Z\times\mathbb Z$ be a finite set (the unmarked pairs $(a,b)\in A\times B$ with $a+b\notin C^\star$). Let $\pi:\mathbb Z\to[L]$ assign to each first coordinate $a$ its part, and let $p>0$. For $i\in[L]$ and $r\in[p]$ define the load
--
--   $$d_{i,r}=\bigl|\{(a,b)\in U:\ \pi(a)=i,\ a+b\equiv r\ (\mathrm{mod}\ p)\}\bigr| .$$
--
--   Then
--
--   $$\sum_{i\in[L]}\sum_{r\in[p]}d_{i,r}^2=\bigl|\{((a,b),(a',b'))\in U\times U:\ \pi(a)=\pi(a'),\ a+b\equiv a'+b'\ (\mathrm{mod}\ p)\}\bigr| .$$
--
--   In words, $\sum_{i,r}d_{i,r}^2$ is the number of ordered pairs $(a,b),(a',b')$ such that $a,a'$ belong to the same set, $a+b\equiv_p a'+b'$, and that sum is unmarked. This is the quantity whose expectation Lemma 4.3 bounds by $2n^2$ through a four-case analysis.
--
--   **Formalization Note** The residue is Lean's `% p`, which lies in $[0,p)$ for $p>0$. The partition is given by its part map $\pi$.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, proof of Lemma 4.3 ('sum_{i,r} d_{i,r}^2 is the number of ordered pairs (a,b),(a',b') such that a, a' belong to the same set, a+b ≡_p a'+b' and that sum is unmarked'), p.11

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Proof of Lemma 4.3, first sentence, p.11: with `U` the unmarked pairs, `π a` the part of
`a`, and `d_{i,r} = |{(a,b) ∈ U : π a = i, a + b ≡ r (mod p)}|`, the sum `∑_{i,r} d_{i,r}^2` is
the number of ordered pairs `((a,b),(a',b'))` of unmarked pairs with `a, a'` in the same part
and `a + b ≡ a' + b' (mod p)`. -/
theorem load_sq_pairs (L : ℕ) (U : Finset (ℤ × ℤ)) (π : ℤ → Fin L) (p : ℤ) (hp : 0 < p) :
    ∑ i : Fin L, ∑ r ∈ Finset.Ico 0 p,
        ((U.filter (fun x => π x.1 = i ∧ (x.1 + x.2) % p = r)).card) ^ 2 =
      ((U ×ˢ U).filter (fun x => π x.1.1 = π x.2.1 ∧
        (x.1.1 + x.1.2) % p = (x.2.1 + x.2.2) % p)).card := by sorry

end RecoveryStorage3SUM.Tradeoff
