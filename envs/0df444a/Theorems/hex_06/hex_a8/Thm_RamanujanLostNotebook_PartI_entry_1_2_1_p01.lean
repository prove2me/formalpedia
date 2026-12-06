-- Prove2me | Theorems.hex_06.hex_a8.Thm_RamanujanLostNotebook_PartI_entry_1_2_1_p01
-- name    : RamanujanLostNotebook.PartI.entry_1_2_1_p01
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:22:21.758312+00:00
-- url     : https://prove2.me/theorems/06a8322c-3269-4630-9451-5861c7e040ca
-- title:
--   Quintuple product on the regular locus
-- statement:
--   Notation: ** means exponentiation; l denotes lambda. f(a,b)=sum over n in Z of a^(n(n+1)/2)*b^(n(n-1)/2); phi(z)=sum over n in Z of z^(n²); psi(z)=sum over n≥0 of z^(n(n+1)/2); e(z)=product over n≥1 of (1-z^n); chi(z)=product over n≥0 of (1+z^(2n+1)); poch(a,z)=product over n≥0 of (1-a*z^n). R(q)=q^(1/5)*poch(q,q⁵)*poch(q⁴,q⁵)/(poch(q²,q⁵)*poch(q³,q⁵)); rr(t) means R(exp(t)) with root exp(t/5). For every complex lambda,x with |lambda*x^3|<1. Quintuple product on the regular locus. With the definitions below, f(-(l**2)*x**3,-l*x**6)+x*f(-l,-(l**2)*x**9) = f(-(x**2),-l*x)*e(l*x**3)/f(-x,-l*x**2). Require these displayed denominators nonzero: f(-x,-l*x**2). Differs from the printed source: we require nonzero displayed denominators (f(-x,-l*x**2)); these regular-locus conditions are our explicit safeguards against totalized division. The independent pre-compile audit confirms the print and typed form agree on their common domain: printed maximum scaled residual 3.43e-80 (79 agreeing decimal digits), typed maximum scaled residual 3.43e-80 (79 agreeing decimal digits).
--
--   **Discrepancy from the printed source.** Differs from the printed source: we require nonzero displayed denominators (f(-x,-l*x**2)); these regular-locus conditions are our explicit safeguards against totalized division. The independent pre-compile audit confirms the print and typed form agree on their common domain: printed maximum scaled residual 3.43e-80 (79 agreeing decimal digits), typed maximum scaled residual 3.43e-80 (79 agreeing decimal digits).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Entry 1.2.1, p. 14, eq. (1.2.6).

import Mathlib
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_18.hex_45.Def_RamanujanLostNotebook_PartI_shared_ramanujanTheta

namespace RamanujanLostNotebook.PartI
theorem entry_1_2_1_p01 (l x : ℂ) (h : ‖l * x ^ 3‖ < 1) (hden1 : (ramanujanTheta ((-x)) (((-l) * (x ^ 2)))) ≠ 0) :
    ((ramanujanTheta (((-(l ^ 2)) * (x ^ 3))) (((-l) * (x ^ 6)))) + (x * (ramanujanTheta ((-l)) (((-(l ^ 2)) * (x ^ 9)))))) = (((ramanujanTheta ((-(x ^ 2))) (((-l) * x))) * (eulerF ((l * (x ^ 3))))) / (ramanujanTheta ((-x)) (((-l) * (x ^ 2))))) := by sorry
end RamanujanLostNotebook.PartI
