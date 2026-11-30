-- Prove2me | Theorems.hex_10.hex_66.Thm_RecoveryStorage3SUM_Tradeoff_certified_answers_agree
-- name    : RecoveryStorage3SUM.Tradeoff.certified_answers_agree
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:13:02.962962+00:00
-- url     : https://prove2.me/theorems/1066fcc3-cfe5-5d18-8612-5b6b9f85a709
-- title:
--   Section 5.3 / Claim 5.2: certified runs answer correctly and agree
-- statement:
--   Certified runs give correct and identical answers, from Section 5.3 ('By Claim 5.1, all certified runs give the same answer'), p.16, and the first statement of Claim 5.2.
--
--   Let $J\in\mathbb N$ be the number of runs. For each run $j\in[J]$ let $z_j\in\mathbb Z$ be its value and $\mathrm{cert}(j)$ the statement that it is certified for the target. Let $\mathrm{count}\in\mathbb Z$. Assume every certified run is exact: $\mathrm{cert}(j)\Rightarrow z_j=\mathrm{count}$. Then
--
--   1. every certified run answers correctly: $\mathrm{cert}(j)\Rightarrow\bigl(z_j>0\iff\mathrm{count}>0\bigr)$;
--   2. any two certified runs answer alike: $\mathrm{cert}(j)\wedge\mathrm{cert}(k)\Rightarrow\bigl(z_j>0\iff z_k>0\bigr)$.
--
--   By Claim 5.1, a run certified for $c$ has $z_j(c)=\mathrm{count}_{A'\times B'}(c)$. So the query procedure with the check, which answers *yes* iff $z_j(c)>0$ for some certified run $j$, gives the correct answer regardless of which certified run it uses. This holds for every data structure that the preprocessing outputs.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 5.3 ('If some run j is certified for c, the answer for c is yes if z_j(c) > 0, and no otherwise. By Claim 5.1, all certified runs give the same answer'), p.16; Claim 5.2 first statement and proof, p.16

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Section 5.3, p.16 ("By Claim 5.1, all certified runs give the same answer") and Claim 5.2,
first statement: if every certified run has the exact value `z_j = count`, then the answer
`z_j > 0` of any certified run is correct (`↔ count > 0`), and any two certified runs give the
same answer. -/
theorem certified_answers_agree (J : ℕ) (cert : Fin J → Prop) (z : Fin J → ℤ) (count : ℤ)
    (hexact : ∀ j, cert j → z j = count) :
    (∀ j, cert j → (0 < z j ↔ 0 < count)) ∧
      (∀ j k, cert j → cert k → (0 < z j ↔ 0 < z k)) := by sorry

end RecoveryStorage3SUM.Tradeoff
