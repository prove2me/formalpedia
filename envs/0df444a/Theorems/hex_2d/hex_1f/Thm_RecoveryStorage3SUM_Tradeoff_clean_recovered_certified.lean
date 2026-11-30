-- Prove2me | Theorems.hex_2d.hex_1f.Thm_RecoveryStorage3SUM_Tradeoff_clean_recovered_certified
-- name    : RecoveryStorage3SUM.Tradeoff.clean_recovered_certified
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:04:01.193469+00:00
-- url     : https://prove2.me/theorems/2d1fcaae-f7f7-5344-8593-3029da3ccce4
-- title:
--   Claim 5.2: a clean run with $out=M_r$ has $\widehat\Phi(c)=\Phi(c)$
-- statement:
--   A clean run that recovers $M_r$ is certified, the second statement of Claim 5.2, Section 5.3, p.16.
--
--   Let $\mathrm{cls}\subseteq\mathbb Z\times\mathbb Z$ be a finite set of pairs (the class of $r$), let $C^\star\subseteq\mathbb Z$ be the marked set, and let $c$ be a target. Suppose the run is clean for $c$: every $(a,b)\in\mathrm{cls}$ with $a+b\in C^\star$ has $a+b=c$. Let $M_r=\{(a,b)\in\mathrm{cls}: a+b\notin C^\star\}$. Then
--
--   $$\sum_{(a,b)\in M_r}(a+b-c)^2=\sum_{(a,b)\in\mathrm{cls}}(a+b-c)^2 .$$
--
--   In other words, if $\mathrm{Recover}(r)$ outputs $\mathrm{out}=M_r$, then $\widehat\Phi(c)=\Phi(c)$ and the run is certified for $c$. After a successful preprocessing, Corollary 4.11 provides such a run for every possible target, so the data structure with the check does not report failure for any target of any query.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 5.3, Claim 5.2 second statement and proof ('By Corollary 4.11, some run is clean for c and its Recover(r) outputs all of M_r ... By Claim 5.1, the run is certified for c'), p.16

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Claim 5.2, second statement, p.16: in a run that is clean for `c` (every marked sum in the
class of `r` equals `c`), a `Recover(r)` output equal to `M_r` (the unmarked pairs of the
class) is certified: `Φ̂(c) = ∑_{M_r} (a+b-c)^2 = ∑_{class} (a+b-c)^2 = Φ(c)`. -/
theorem clean_recovered_certified (cls : Finset (ℤ × ℤ)) (marked : Finset ℤ) (c : ℤ)
    (hclean : ∀ x ∈ cls, x.1 + x.2 ∈ marked → x.1 + x.2 = c) :
    (∑ x ∈ cls.filter (fun x => x.1 + x.2 ∉ marked), (x.1 + x.2 - c) ^ 2) =
      ∑ x ∈ cls, (x.1 + x.2 - c) ^ 2 := by sorry

end RecoveryStorage3SUM.Tradeoff
