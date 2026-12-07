-- Prove2me | Theorems.hex_22.hex_7e.Thm_RamanujanLostNotebook_PartI_entry_17_2_3
-- name    : RamanujanLostNotebook.PartI.entry_17_2_3
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:11:41.905983+00:00
-- url     : https://prove2.me/theorems/227ec4f1-40cc-4607-82b8-ecff265a36b7
-- title:
--   Eta quotient identity at n=4
-- statement:
--   Differs from the printed source: the reciprocal of u/v+v/u in (17.2.2), p.375, is stated on its explicitly nonzero locus. The book does not state this denominator condition for complex q. We add only this regularity condition and do not infer that it is necessary somewhere in the source domain; numerical tests are evidence, not a proof of global nonvanishing. Independent pre-compile audit confirms the original regularity disclosure and unchanged formula: normalized residual 1.04e-100; global nonvanishing remains unproved. For every complex w with Re(w)<0, put q=exp(w). Fractional powers mean exp(r*w). Write F(q)=∏_(j≥1)(1-q^j) and E(w;a,b,c)=F(exp(a*w))/(exp(c*w)*F(exp(b*w))). Put u=F(q)/(q^(1/6)*F(q^5)), v=F(q^4)/(q^(4/6)*F(q^20)). Require u/v+v/u≠0. Then (u*v)^3+(5/(u*v))^3 = (u/v)^5+(v/u)^5-8*((u/v)^3+(v/u)^3)+4*(u/v+v/u)+4/(u/v+v/u). Here root(x,n)=x^(1/n) and pow(x,p,d)=x^(p/d).
--
--   **Discrepancy from the printed source.** Differs from the printed source: the reciprocal of u/v+v/u in (17.2.2), p.375, is stated on its explicitly nonzero locus. The book does not state this denominator condition for complex q. We add only this regularity condition and do not infer that it is necessary somewhere in the source domain; numerical tests are evidence, not a proof of global nonvanishing. Independent pre-compile audit confirms the original regularity disclosure and unchanged formula: normalized residual 1.04e-100; global nonvanishing remains unproved.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 17, Entry 17.2.3, p. 375, eq. (17.2.2).

import Mathlib
import Definitions.hex_76.hex_c5.Def_RamanujanLostNotebook_PartI_ch17_ch17EtaQuotient
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf

namespace RamanujanLostNotebook.PartI
theorem entry_17_2_3 (w : ℂ) (hw : w.re < 0)
    (hden : (ch17EtaQuotient w 1 5 (1 / 6)) / (ch17EtaQuotient w 4 20 (4 / 6)) + (ch17EtaQuotient w 4 20 (4 / 6)) / (ch17EtaQuotient w 1 5 (1 / 6)) ≠ 0) :
    let u : ℂ := ch17EtaQuotient w 1 5 (1 / 6);
    let v : ℂ := ch17EtaQuotient w 4 20 (4 / 6);
    (((u * v) ^ 3) + ((5 / (u * v)) ^ 3)) = ((((((u / v) ^ 5) + ((v / u) ^ 5)) - (8 * (((u / v) ^ 3) + ((v / u) ^ 3)))) + (4 * ((u / v) + (v / u)))) + (4 / ((u / v) + (v / u)))) := by sorry
end RamanujanLostNotebook.PartI
