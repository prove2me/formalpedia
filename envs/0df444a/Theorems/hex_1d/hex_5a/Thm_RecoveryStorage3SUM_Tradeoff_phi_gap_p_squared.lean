-- Prove2me | Theorems.hex_1d.hex_5a.Thm_RecoveryStorage3SUM_Tradeoff_phi_gap_p_squared
-- name    : RecoveryStorage3SUM.Tradeoff.phi_gap_p_squared
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:12:01.553455+00:00
-- url     : https://prove2.me/theorems/1d5adc3f-46c7-59ff-a636-530c17922261
-- title:
--   Claim 5.1, sharpened: $p^2\cdot\#\{\text{missed pairs, sum}\ne c\}\le\Phi(c)-\widehat\Phi(c)$
-- statement:
--   Each missed pair costs at least $p^2$ in the certification gap. This sharpens the quantitative form of Claim 5.1 (p.15).
--
--   Let $p>0$ and let $c$ be a target. Let $\mathrm{cls}$ be a finite set of integer pairs all of whose sums satisfy $(a+b)\bmod p=c\bmod p$; in the paper it is the class of $r=c\bmod p$. Let $\mathrm{out}\subseteq\mathrm{cls}$ be the output of $\mathrm{Recover}(r)$, and let $\Phi(c)=\sum_{\mathrm{cls}}(a+b-c)^2$ and $\widehat\Phi(c)=\sum_{\mathrm{out}}(a+b-c)^2$. Then
--
--   $$p^2\cdot\bigl|\{(a,b)\in\mathrm{cls}\setminus\mathrm{out}:\ a+b\ne c\}\bigr|\ \le\ \Phi(c)-\widehat\Phi(c).$$
--
--   The reason is that a sum $s\ne c$ in the residue class of $c$ differs from $c$ by a nonzero multiple of $p$, so $(s-c)^2\ge p^2$. Claim 5.1 says the gap vanishes if and only if no such pair is missing. This statement shows that otherwise the gap is at least $p^2=\tilde\Theta(n^{4-2\delta})$. Certified and uncertified runs are therefore separated by a wide margin, and the gap divided by $p^2$ bounds the number of missed pairs, and hence the error $z_j(c)-\mathrm{count}_{A'\times B'}(c)$.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 5.3, Claim 5.1 and its proof ('Phi(c) - Phi^(c) is the sum of (a+b-c)^2 over the pairs of the class of r that are not in out ... A term is zero if and only if a+b = c'), p.15; quantitative sharpening using a+b = c (mod p)

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Sharper quantitative form of Claim 5.1, p.15: inside the class of `r = c mod p` every sum is
`≡ c (mod p)`, so a sum `s ≠ c` satisfies `|s - c| ≥ p`. Hence, for `out ⊆ cls`, the certification
gap is at least `p²` times the number of pairs of the class missing from `out` whose sum differs
from `c`: `p² · |{x ∈ cls \ out : x₁ + x₂ ≠ c}| ≤ Φ(c) - Φ̂(c)`. -/
theorem phi_gap_p_squared (cls out : Finset (ℤ × ℤ)) (p c : ℤ) (hp : 0 < p) (h : out ⊆ cls)
    (hcls : ∀ x ∈ cls, (x.1 + x.2) % p = c % p) :
    p ^ 2 * (((cls \ out).filter (fun x => x.1 + x.2 ≠ c)).card : ℤ) ≤
      ∑ x ∈ cls, (x.1 + x.2 - c) ^ 2 - ∑ x ∈ out, (x.1 + x.2 - c) ^ 2 := by sorry

end RecoveryStorage3SUM.Tradeoff
