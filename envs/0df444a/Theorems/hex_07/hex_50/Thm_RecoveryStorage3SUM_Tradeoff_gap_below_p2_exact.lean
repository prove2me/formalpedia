-- Prove2me | Theorems.hex_07.hex_50.Thm_RecoveryStorage3SUM_Tradeoff_gap_below_p2_exact
-- name    : RecoveryStorage3SUM.Tradeoff.gap_below_p2_exact
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:16:06.113965+00:00
-- url     : https://prove2.me/theorems/075029f5-cf6b-5013-b980-e6fa81a275bc
-- title:
--   Section 5.3, relaxed: $\Phi(c)-\widehat\Phi(c)<p^2$ already implies $z_j(c)=\mathrm{count}(c)$
-- statement:
--   A relaxed certification test that remains correct. This combines Claims 4.9 and 5.1 (pp.13, 15).
--
--   Fix a run, a modulus $p>0$ and a target $c$. Let $\mathrm{cls}$ be the class of $r=c\bmod p$, so every pair in it has $(a+b)\bmod p=c\bmod p$. Let $\mathrm{out}\subseteq\mathrm{cls}$ be the output of $\mathrm{Recover}(r)$, and $Q\subseteq\mathrm{cls}$ the pairs of $A'\times B'$ in the class. Write
--   $$z=|Q|-\bigl|\{(a,b)\in\mathrm{out}\cap Q:\ a+b\ne c\}\bigr|,\qquad\mathrm{count}=\bigl|\{(a,b)\in Q:\ a+b=c\}\bigr|,$$
--   i.e. $z=z_j(c)$ and $\mathrm{count}=\mathrm{count}_{A'\times B'}(c)$, and let $\Phi(c)=\sum_{\mathrm{cls}}(a+b-c)^2$ and $\widehat\Phi(c)=\sum_{\mathrm{out}}(a+b-c)^2$. Then:
--
--   1. $p^2\,\bigl(z_j(c)-\mathrm{count}_{A'\times B'}(c)\bigr)\le\Phi(c)-\widehat\Phi(c)$;
--   2. if $\Phi(c)-\widehat\Phi(c)<p^2$, then $z_j(c)=\mathrm{count}_{A'\times B'}(c)$.
--
--   Section 5.3 certifies a run only when $\Phi(c)=\widehat\Phi(c)$. By this statement, the weaker test $\Phi(c)-\widehat\Phi(c)<p^2$ already guarantees that $z_j(c)$ is exact. The reason is that a missed pair whose sum differs from $c$ has a sum in the same residue class as $c$, hence at distance at least $p$ from $c$, and adds at least $p^2$ to the gap.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.2, Claim 4.9, p.13, and Section 5.3, Claim 5.1 ('The run is certified for c if Phi(c) = Phi^(c)'), p.15; relaxed certification threshold p^2

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Relaxed certification, combining Claims 4.9 and 5.1, pp.13 and 15: let `cls` be the class of
`r = c mod p` (all sums `≡ c (mod p)`), `out ⊆ cls` the output of `Recover(r)`, `Q ⊆ cls` the pairs
of `A' × B'` in the class, `z = |Q| - |{x ∈ out ∩ Q : x₁ + x₂ ≠ c}|` and
`count = |{x ∈ Q : x₁ + x₂ = c}|`. Then `p² (z - count) ≤ Φ(c) - Φ̂(c)`; in particular, any run with
gap `Φ(c) - Φ̂(c) < p²` already has `z = count`, not only a run with gap `0`. -/
theorem gap_below_p2_exact (cls out Q : Finset (ℤ × ℤ)) (p c : ℤ) (hp : 0 < p) (hout : out ⊆ cls)
    (hQ : Q ⊆ cls) (hcls : ∀ x ∈ cls, (x.1 + x.2) % p = c % p) :
    p ^ 2 * (((Q.card : ℤ) - ((out ∩ Q).filter (fun x => x.1 + x.2 ≠ c)).card) -
        (Q.filter (fun x => x.1 + x.2 = c)).card) ≤
        ∑ x ∈ cls, (x.1 + x.2 - c) ^ 2 - ∑ x ∈ out, (x.1 + x.2 - c) ^ 2 ∧
      (∑ x ∈ cls, (x.1 + x.2 - c) ^ 2 - ∑ x ∈ out, (x.1 + x.2 - c) ^ 2 < p ^ 2 →
        (Q.card : ℤ) - ((out ∩ Q).filter (fun x => x.1 + x.2 ≠ c)).card =
          (Q.filter (fun x => x.1 + x.2 = c)).card) := by sorry

end RecoveryStorage3SUM.Tradeoff
