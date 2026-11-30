-- Prove2me | Theorems.hex_42.hex_cd.Thm_RecoveryStorage3SUM_Tradeoff_bucket_recover
-- name    : RecoveryStorage3SUM.Tradeoff.bucket_recover
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:49:20.446238+00:00
-- url     : https://prove2.me/theorems/42cdd2eb-7d2b-5ff6-82d5-5d960c1d2973
-- title:
--   Section 1.1: the class pairs with first coordinate $a$ are $\{a\}\times B_{b \bmod p}$
-- statement:
--   Recovering a row of a residue class from one preimage, from Section 1.1, p.4.
--
--   Let $B\subseteq\mathbb Z$ be finite and let $p,a,b\in\mathbb Z$. Then
--
--   $$\{(a,\hat b):\ \hat b\in B,\ a+\hat b\equiv a+b\ (\mathrm{mod}\ p)\}=\{a\}\times\{\hat b\in B:\ \hat b\equiv b\ (\mathrm{mod}\ p)\}.$$
--
--   In words: the pairs with first coordinate $a$ in the class of the residue $a+b \bmod p$ are exactly the pairs $(a,\hat b)$ with $\hat b$ in the bucket of $b$. This is the step of the overview stating that, from a single preimage $(a,b)$ returned by an inversion structure, 'we can recover all the pairs $(a,\hat b)$ with $\hat b\equiv b\pmod p$, by simply storing the set $B$ bucketed by residue mod $p$'.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 1.1 ('Using this preimage we can recover all the pairs (a, b^) with b^ ≡ b (mod p), by simply storing the set B bucketed by residue mod p'), p.4

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Section 1.1, p.4 ("Using this preimage we can recover all the pairs `(a, b̂)` with
`b̂ ≡ b (mod p)`, by simply storing the set `B` bucketed by residue mod `p`"): the pairs of the
class of `a + b` with first coordinate `a` are exactly `{a} × {b̂ ∈ B : b̂ ≡ b (mod p)}`. -/
theorem bucket_recover (B : Finset ℤ) (p a b : ℤ) :
    (({a} : Finset ℤ) ×ˢ B).filter (fun x => (x.1 + x.2) % p = (a + b) % p) =
      ({a} : Finset ℤ) ×ˢ B.filter (fun b' => b' % p = b % p) := by sorry

end RecoveryStorage3SUM.Tradeoff
