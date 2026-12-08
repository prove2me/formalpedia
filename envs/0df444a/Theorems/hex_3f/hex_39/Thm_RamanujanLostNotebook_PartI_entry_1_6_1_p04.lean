-- Prove2me | Theorems.hex_3f.hex_39.Thm_RamanujanLostNotebook_PartI_entry_1_6_1_p04
-- name    : RamanujanLostNotebook.PartI.entry_1_6_1_p04
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:22:20.346535+00:00
-- url     : https://prove2.me/theorems/3f398a1f-4880-4b60-b6e7-8636fc50284f
-- title:
--   Degree-five quotient 4
-- statement:
--   Notation: ** means exponentiation; l denotes lambda. f(a,b)=sum over n in Z of a^(n(n+1)/2)*b^(n(n-1)/2); phi(z)=sum over n in Z of z^(n²); psi(z)=sum over n≥0 of z^(n(n+1)/2); e(z)=product over n≥1 of (1-z^n); chi(z)=product over n≥0 of (1+z^(2n+1)); poch(a,z)=product over n≥0 of (1-a*z^n). R(q)=q^(1/5)*poch(q,q⁵)*poch(q⁴,q⁵)/(poch(q²,q⁵)*poch(q³,q⁵)); rr(t) means R(exp(t)) with root exp(t/5). For every complex q with |q|<1. Degree-five quotient 4. With the definitions below, e(q)**6/(q*e(q**5)**6) = phi(-q)**4/phi(-(q**5))**4*(5*phi(-(q**5))**2-phi(-q)**2)/(phi(-(q**5))**2-phi(-q)**2). Require these displayed denominators nonzero: q, e(q**5), phi(-(q**5)), phi(-(q**5))**2-phi(-q)**2. Differs from the printed source: we require nonzero displayed denominators (q, e(q**5), phi(-(q**5)), phi(-(q**5))**2-phi(-q)**2); these regular-locus conditions are our explicit safeguards against totalized division. The independent pre-compile audit confirms the print and typed form agree on their common domain: printed maximum scaled residual 5.06e-80 (79 agreeing decimal digits), typed maximum scaled residual 5.06e-80 (79 agreeing decimal digits).
--
--   **Discrepancy from the printed source.** Differs from the printed source: we require nonzero displayed denominators (q, e(q**5), phi(-(q**5)), phi(-(q**5))**2-phi(-q)**2); these regular-locus conditions are our explicit safeguards against totalized division. The independent pre-compile audit confirms the print and typed form agree on their common domain: printed maximum scaled residual 5.06e-80 (79 agreeing decimal digits), typed maximum scaled residual 5.06e-80 (79 agreeing decimal digits).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Entry 1.6.1, p. 26, eq. (iv).

import Mathlib
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi

namespace RamanujanLostNotebook.PartI
theorem entry_1_6_1_p04 (q : ℂ) (hq : ‖q‖ < 1) (hden1 : q ≠ 0) (hden2 : (eulerF ((q ^ 5))) ≠ 0) (hden3 : (thetaPhi ((-(q ^ 5)))) ≠ 0) (hden4 : (((thetaPhi ((-(q ^ 5)))) ^ 2) - ((thetaPhi ((-q))) ^ 2)) ≠ 0) :
    (((eulerF (q)) ^ 6) / (q * ((eulerF ((q ^ 5))) ^ 6))) = (((((thetaPhi ((-q))) ^ 4) / ((thetaPhi ((-(q ^ 5)))) ^ 4)) * ((5 * ((thetaPhi ((-(q ^ 5)))) ^ 2)) - ((thetaPhi ((-q))) ^ 2))) / (((thetaPhi ((-(q ^ 5)))) ^ 2) - ((thetaPhi ((-q))) ^ 2))) := by sorry
end RamanujanLostNotebook.PartI
