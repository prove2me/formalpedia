-- Prove2me | Theorems.hex_26.hex_bc.Thm_RecoveryStorage3SUM_Tradeoff_recover_all
-- name    : RecoveryStorage3SUM.Tradeoff.recover_all
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:50:58.86038+00:00
-- url     : https://prove2.me/theorems/26bc6ed6-c847-4418-bb6c-ae350d876551
-- title:
--   Lemma 4.10: if every first coordinate of $M_r$ is discovered, $\mathrm{out}=M_r$
-- statement:
--   Deterministic core of the proof of Lemma 4.10 (complete single-run recovery), p.13.
--
--   Let $A,B\subseteq\mathbb Z$ be finite, let $C^\star$ be the marked set, let $p,r\in\mathbb Z$, and let
--
--   $$M_r=\{(a,b)\in A\times B:\ (a+b)\bmod p=r,\ a+b\notin C^\star\}$$
--
--   be the unmarked pairs of the residue class $r$. Let $\widehat A\subseteq A$ be the set of discovered first coordinates. Assume the reading cap does not stop the expansion (Lemma 4.8), so that for each $a\in\widehat A$ the set $B_{(r-a)\bmod p}$ is read in full and every unmarked pair is emitted. Then the output is
--
--   $$\mathrm{out}=\{(a,b)\in\widehat A\times B:\ (a+b)\bmod p=r,\ a+b\notin C^\star\}.$$
--
--   If every first coordinate occurring in $M_r$ belongs to $\widehat A$ (Lemma 4.7), then
--
--   $$\mathrm{out}=M_r.$$
--
--   **Formalization Note** The residue is the integer `%`; the output is modelled as the filtered product $\widehat A\times B$.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.3, proof of Lemma 4.10, p.13; Observation 4.5, p.12

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Proof of Lemma 4.10, p.13: when the expansion reads `B_{(r-a) mod p}` in full for every
discovered first coordinate `a ∈ Â ⊆ A`, it emits exactly the unmarked pairs of `Â × B` in residue
class `r`. If every first coordinate of `M_r` was discovered, the output is all of `M_r`. -/
theorem recover_all (A B Ahat Cstar : Finset ℤ) (p r : ℤ) (hA : Ahat ⊆ A)
    (hcov : ∀ x ∈ (A ×ˢ B).filter (fun x => (x.1 + x.2) % p = r ∧ x.1 + x.2 ∉ Cstar), x.1 ∈ Ahat) :
    (Ahat ×ˢ B).filter (fun x => (x.1 + x.2) % p = r ∧ x.1 + x.2 ∉ Cstar) =
      (A ×ˢ B).filter (fun x => (x.1 + x.2) % p = r ∧ x.1 + x.2 ∉ Cstar) := by sorry

end RecoveryStorage3SUM.Tradeoff
