-- Prove2me | Theorems.hex_24.hex_89.Thm_RecoveryStorage3SUM_Tradeoff_certify_general_weight
-- name    : RecoveryStorage3SUM.Tradeoff.certify_general_weight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:34:42.160343+00:00
-- url     : https://prove2.me/theorems/24890ffe-8b35-52ac-9f71-b5accbc0cc69
-- title:
--   Claim 5.1 generalized: certification with any weight $w\ge0$ vanishing exactly at $c$
-- statement:
--   The certification check with a general weight, a generalization of Claim 5.1, Section 5.3, p.15.
--
--   Let $\mathrm{cls}\subseteq\mathbb Z\times\mathbb Z$ be a finite set of pairs (the class of $r$), let $\mathrm{out}\subseteq\mathrm{cls}$, and let $c$ be a target. Let $w:\mathbb Z\to\mathbb R$ be any weight with $w(s)\ge0$ for all $s$ and $w(s)=0$ if and only if $s=c$. Then
--
--   $$\sum_{(a,b)\in\mathrm{out}}w(a+b)\le\sum_{(a,b)\in\mathrm{cls}}w(a+b),$$
--
--   and equality holds if and only if every pair $(a,b)\in\mathrm{cls}$ that is not in $\mathrm{out}$ has $a+b=c$.
--
--   The paper uses $w(s)=(s-c)^2$, which gives $\widehat\Phi(c)\le\Phi(c)$ with equality iff $\mathrm{out}$ contains every pair of the class whose sum differs from $c$. The argument needs only that $w$ is nonnegative and vanishes exactly at $c$. The square is singled out because it is a polynomial in $s$, which makes $\Phi(c)$ computable from the target-independent arrays $U_0,U_1,U_2$.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 5.3, Claim 5.1 and its proof ('Every term of this sum is nonnegative. A term is zero if and only if a+b=c'), p.15 (generalized from w(s)=(s-c)^2)

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Generalization of Claim 5.1, p.15: the certification check works with any weight
`w ≥ 0` vanishing exactly at the target `c` in place of `(s - c)^2`. If `out ⊆ cls`, then
`∑_out w(a+b) ≤ ∑_cls w(a+b)`, with equality iff every pair of the class missing from `out`
sums to `c`. -/
theorem certify_general_weight (cls out : Finset (ℤ × ℤ)) (c : ℤ) (w : ℤ → ℝ)
    (hw0 : ∀ s, 0 ≤ w s) (hwc : ∀ s, w s = 0 ↔ s = c) (h : out ⊆ cls) :
    (∑ x ∈ out, w (x.1 + x.2)) ≤ ∑ x ∈ cls, w (x.1 + x.2) ∧
      ((∑ x ∈ out, w (x.1 + x.2)) = ∑ x ∈ cls, w (x.1 + x.2) ↔
        ∀ x ∈ cls, x ∉ out → x.1 + x.2 = c) := by sorry

end RecoveryStorage3SUM.Tradeoff
