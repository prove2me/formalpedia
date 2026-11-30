-- Prove2me | Theorems.hex_39.hex_b3.Thm_RecoveryStorage3SUM_Tradeoff_cong_split
-- name    : RecoveryStorage3SUM.Tradeoff.cong_split
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:01:57.848655+00:00
-- url     : https://prove2.me/theorems/39b35428-db8a-549a-8a57-7fed5693934d
-- title:
--   Equation (1): $\mathrm{cong}(r)$ = count + marked others + unmarked others
-- statement:
--   Equation (1), Section 3 (overview), p.4.
--
--   Fix a target $c$ and a run with prime $p$, and let $P$ be the set of pairs $(a,b)\in A'\times B'$ whose sum is congruent to $c$ modulo $p$, so that $|P|=\mathrm{cong}(r)$ with $r=c\bmod p$. Every such pair has a true sum that is either $c$, a marked value other than $c$, or an unmarked value other than $c$. Hence
--
--   $$\mathrm{cong}(r)=\mathrm{count}_{A'\times B'}(c)+\bigl|\{\text{pairs with marked sum}\ne c\}\bigr|+\bigl|\{\text{pairs with unmarked sum}\ne c\}\bigr|.$$
--
--   The query procedure recovers the last term (the unmarked pairs, via the FN structures) and subtracts it. The middle term vanishes in a clean run, which leaves exactly $\mathrm{count}_{A'\times B'}(c)$.
--
--   **Formalization Note** $P$ is an arbitrary finite set of integer pairs and $C^\star$ an arbitrary finite set of integers; the identity is the three-way partition of $P$ by the true sum.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 3 (overview), Equation (1), p.4

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Equation (1), Section 3, p.4: the pairs `P` of `A' × B'` congruent to the target `c` split by
their true sum into those summing to `c`, those with a marked sum `≠ c`, and those with an unmarked
sum `≠ c`:
`cong(r) = count_{A'×B'}(c) + |{marked sum ≠ c}| + |{unmarked sum ≠ c}|`. -/
theorem cong_split (P : Finset (ℤ × ℤ)) (Cstar : Finset ℤ) (c : ℤ) :
    P.card = (P.filter (fun x => x.1 + x.2 = c)).card +
      (P.filter (fun x => x.1 + x.2 ≠ c ∧ x.1 + x.2 ∈ Cstar)).card +
      (P.filter (fun x => x.1 + x.2 ≠ c ∧ x.1 + x.2 ∉ Cstar)).card := by sorry

end RecoveryStorage3SUM.Tradeoff
