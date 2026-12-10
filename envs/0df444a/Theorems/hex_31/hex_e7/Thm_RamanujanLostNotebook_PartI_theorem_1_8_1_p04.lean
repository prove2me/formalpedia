-- Prove2me | Theorems.hex_31.hex_e7.Thm_RamanujanLostNotebook_PartI_theorem_1_8_1_p04
-- name    : RamanujanLostNotebook.PartI.theorem_1_8_1_p04
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:23:18.601381+00:00
-- url     : https://prove2.me/theorems/31e72db3-bec7-43b0-988d-ecffab416b5a
-- title:
--   Editorial discriminant identification 2
-- statement:
--   Notation: ** means exponentiation; l denotes lambda. f(a,b)=sum over n in Z of a^(n(n+1)/2)*b^(n(n-1)/2); phi(z)=sum over n in Z of z^(n²); psi(z)=sum over n≥0 of z^(n(n+1)/2); e(z)=product over n≥1 of (1-z^n); chi(z)=product over n≥0 of (1+z^(2n+1)); poch(a,z)=product over n≥0 of (1-a*z^n). R(q)=q^(1/5)*poch(q,q⁵)*poch(q⁴,q⁵)/(poch(q²,q⁵)*poch(q³,q⁵)); rr(t) means R(exp(t)) with root exp(t/5). For every complex q with |q|<1. Editorial discriminant identification 2. With the definitions below, q**5/chi(q**5)**24 = -(q**10*e(q**10)**24)/(-(q**5)*e(-(q**5))**24). Require these displayed denominators nonzero: q. Differs from the printed source: Delta is expanded as z*(z;z)_infinity^24 at its nome z, so the shifted tau arguments use nomes -q and -q^5. This is only notation expansion. Differs from the printed source: we require nonzero displayed denominators (q); these regular-locus conditions are our explicit safeguards against totalized division. The independent pre-compile audit confirms the print and typed form agree on their common domain: printed maximum scaled residual 1.19e-80 (79 agreeing decimal digits), typed maximum scaled residual 1.19e-80 (79 agreeing decimal digits).
--
--   **Discrepancy from the printed source.** Differs from the printed source: Delta is expanded as z*(z;z)_infinity^24 at its nome z, so the shifted tau arguments use nomes -q and -q^5. This is only notation expansion. Differs from the printed source: we require nonzero displayed denominators (q); these regular-locus conditions are our explicit safeguards against totalized division. The independent pre-compile audit confirms the print and typed form agree on their common domain: printed maximum scaled residual 1.19e-80 (79 agreeing decimal digits), typed maximum scaled residual 1.19e-80 (79 agreeing decimal digits).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Theorem 1.8.1, p. 39, row 2, second equality.

import Mathlib
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_19.hex_3a.Def_RamanujanLostNotebook_PartI_shared_thetaChi

namespace RamanujanLostNotebook.PartI
theorem theorem_1_8_1_p04 (q : ℂ) (hq : ‖q‖ < 1) (hden1 : q ≠ 0) :
    ((q ^ 5) / ((thetaChi ((q ^ 5))) ^ 24)) = ((-((q ^ 10) * ((eulerF ((q ^ 10))) ^ 24))) / ((-(q ^ 5)) * ((eulerF ((-(q ^ 5)))) ^ 24))) := by sorry
end RamanujanLostNotebook.PartI
