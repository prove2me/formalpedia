-- Prove2me | Theorems.hex_47.hex_9b.Thm_RecoveryStorage3SUM_Tradeoff_expansion_exact
-- name    : RecoveryStorage3SUM.Tradeoff.expansion_exact
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:39:26.245144+00:00
-- url     : https://prove2.me/theorems/479b2ab4-16ed-5d34-9068-da4bcc516263
-- title:
--   Lemma 4.10 / Obs. 4.5: the expansion over $\hat A$ outputs exactly $M_r$
-- statement:
--   Lemma 4.10 together with Observation 4.5, Section 4.2, pp.12–13.
--
--   Let $A,B\subseteq\mathbb Z$ be finite, let $C^\star$ be the set of marked values, and let $p,r\in\mathbb Z$ with $0\le r<p$. Write
--
--   $$M_r=\{(a,b)\in A\times B:\ (a+b)\bmod p=r,\ a+b\notin C^\star\}$$
--
--   for the unmarked pairs in the class of $r$. Let $\hat A\subseteq A$ contain every first coordinate occurring in $M_r$. The expansion step of $\mathrm{Recover}(r)$ (without the reading cap) emits $(a,b)$ for every $a\in\hat A$ and $b\in B_{(r-a)\bmod p}$ with $a+b\notin C^\star$. Then its output is exactly $M_r$:
--
--   $$\{(a,b)\in\hat A\times B:\ b\bmod p=(r-a)\bmod p,\ a+b\notin C^\star\}=M_r.$$
--
--   The inclusion of the output in $M_r$ is Observation 4.5. The reverse inclusion is the core of the proof of Lemma 4.10: once every first coordinate of $M_r$ has entered $\hat A$, every pair of $M_r$ is emitted. Lemma 4.8 shows that the cap does not interfere.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.2, Observation 4.5 (p.12) and proof of Lemma 4.10 (p.13)

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Lemma 4.10 with Observation 4.5, p.12–13: if `Â ⊆ A` contains every first coordinate of
`M_r = {(a, b) ∈ A × B : (a + b) mod p = r, a + b ∉ C⋆}`, then the (uncapped) expansion, which
emits `(a, b)` for `a ∈ Â`, `b ∈ B_{(r - a) mod p}` with `a + b ∉ C⋆`, outputs exactly `M_r`. -/
theorem expansion_exact (A B Ahat Cs : Finset ℤ) (p r : ℤ) (hr0 : 0 ≤ r) (hrp : r < p)
    (hAA : Ahat ⊆ A)
    (hcov : ∀ x ∈ (A ×ˢ B).filter (fun x => (x.1 + x.2) % p = r ∧ x.1 + x.2 ∉ Cs), x.1 ∈ Ahat) :
    (Ahat ×ˢ B).filter (fun x => x.2 % p = (r - x.1) % p ∧ x.1 + x.2 ∉ Cs) =
      (A ×ˢ B).filter (fun x => (x.1 + x.2) % p = r ∧ x.1 + x.2 ∉ Cs) := by sorry

end RecoveryStorage3SUM.Tradeoff
