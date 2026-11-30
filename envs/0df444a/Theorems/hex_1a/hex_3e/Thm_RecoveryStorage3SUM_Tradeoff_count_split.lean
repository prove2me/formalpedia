-- Prove2me | Theorems.hex_1a.hex_3e.Thm_RecoveryStorage3SUM_Tradeoff_count_split
-- name    : RecoveryStorage3SUM.Tradeoff.count_split
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:10:39.648678+00:00
-- url     : https://prove2.me/theorems/1a3e19c7-823d-5979-8fd2-5024d7d26fe2
-- title:
--   Claim 4.9: $z_j(c)\ge \mathrm{count}(c)$, with equality in a clean complete run
-- statement:
--   Counting identity behind Claim 4.9 (count correctness), p.13.
--
--   Fix a target $c$ and a run, with $r=c\bmod p$. Let $P\subseteq A'\times B'$ be the pairs whose sum is congruent to $r$, so that $|P|=\mathrm{cong}(r)$. Let $C^\star$ be the marked set, let $M=\{(a,b)\in P:a+b\notin C^\star\}$ be the unmarked pairs of $P$, and let $\mathrm{out}\subseteq M$ be the output of $\mathrm{Recover}(r)$ (Observation 4.5). Define
--
--   $$z=|P|-\bigl|\{(a,b)\in\mathrm{out}:a+b\ne c\}\bigr|,\qquad \mathrm{count}(c)=\bigl|\{(a,b)\in P:a+b=c\}\bigr|.$$
--
--   Then:
--
--   1. $z\ge\mathrm{count}(c)$;
--   2. if $\mathrm{out}=M$ and the run is clean for $c$ (every pair of $P$ with a marked sum sums to $c$), then $z=\mathrm{count}(c)$.
--
--   Hence the query procedure never answers a wrong *no*, and it answers correctly whenever some run is clean for $c$ and recovers all of $M_r$.
--
--   **Formalization Note** The pairs are elements of $\mathbb Z\times\mathbb Z$, and $z$ is computed in $\mathbb Z$. The output is identified with its intersection with $A'\times B'$, as in the definition of $z_j(c)$.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.3, Claim 4.9 and its proof, p.13

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Proof of Claim 4.9, p.13: let `P` be the pairs of `A' × B'` in the residue class of `c`, and let
`out ⊆ M` (the unmarked pairs of `P`). Then `z = |P| - |{(a,b) ∈ out : a + b ≠ c}|` is at least
`count(c) = |{(a,b) ∈ P : a + b = c}|`, with equality when `out` is all of `M` and the run is
clean for `c` (no marked sum in `P` other than `c`). -/
theorem count_split (P out : Finset (ℤ × ℤ)) (Cstar : Finset ℤ) (c : ℤ)
    (hout : out ⊆ P.filter (fun x => x.1 + x.2 ∉ Cstar)) :
    ((P.filter (fun x => x.1 + x.2 = c)).card : ℤ) ≤
        (P.card : ℤ) - (out.filter (fun x => x.1 + x.2 ≠ c)).card ∧
      (out = P.filter (fun x => x.1 + x.2 ∉ Cstar) →
        (∀ x ∈ P, x.1 + x.2 ∈ Cstar → x.1 + x.2 = c) →
        (P.card : ℤ) - (out.filter (fun x => x.1 + x.2 ≠ c)).card =
          (P.filter (fun x => x.1 + x.2 = c)).card) := by sorry

end RecoveryStorage3SUM.Tradeoff
