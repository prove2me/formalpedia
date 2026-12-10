-- Prove2me | Theorems.hex_06.hex_5f.Thm_RamanujanLostNotebook_PartI_equation_1_1_10_p01
-- name    : RamanujanLostNotebook.PartI.equation_1_1_10_p01
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:22:49.287266+00:00
-- url     : https://prove2.me/theorems/065fa4f6-c5c0-4504-813c-4c39998022fb
-- title:
--   First reciprocal Rogers–Ramanujan identity
-- statement:
--   Notation: ** means exponentiation; l denotes lambda. f(a,b)=sum over n in Z of a^(n(n+1)/2)*b^(n(n-1)/2); phi(z)=sum over n in Z of z^(n²); psi(z)=sum over n≥0 of z^(n(n+1)/2); e(z)=product over n≥1 of (1-z^n); chi(z)=product over n≥0 of (1+z^(2n+1)); poch(a,z)=product over n≥0 of (1-a*z^n). R(q)=q^(1/5)*poch(q,q⁵)*poch(q⁴,q⁵)/(poch(q²,q⁵)*poch(q³,q⁵)); rr(t) means R(exp(t)) with root exp(t/5). r=exp(t/5). u=R(q). For every complex t with Re(t)<0, set q=exp(t) and use q^a=exp(a*t). First reciprocal Rogers–Ramanujan identity. With the definitions below, 1/u-1-u = e(r)/(r*e(q**5)). Differs from the printed source: we write q=exp(t), Re(t)<0, and q^a=exp(a*t), explicitly choosing the coherent fractional powers implicit in the print; R is represented by product (1.1.2); the continued-fraction connection is quoted from Rogers and is not stated here under the binding scope ruling. This is our representation choice. The independent pre-compile audit confirms the print and typed form agree on their common domain: printed maximum scaled residual 5.68e-80 (79 agreeing decimal digits), typed maximum scaled residual 5.68e-80 (79 agreeing decimal digits).
--
--   **Discrepancy from the printed source.** Differs from the printed source: we write q=exp(t), Re(t)<0, and q^a=exp(a*t), explicitly choosing the coherent fractional powers implicit in the print; R is represented by product (1.1.2); the continued-fraction connection is quoted from Rogers and is not stated here under the binding scope ruling. This is our representation choice. The independent pre-compile audit confirms the print and typed form agree on their common domain: printed maximum scaled residual 5.68e-80 (79 agreeing decimal digits), typed maximum scaled residual 5.68e-80 (79 agreeing decimal digits).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Equation 1.1.10, p. 11, eq. (1.1.10).

import Mathlib
import Definitions.hex_46.hex_5b.Def_RamanujanLostNotebook_PartI_ch01_ch1R
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf

namespace RamanujanLostNotebook.PartI
theorem equation_1_1_10_p01 (t : ℂ) (ht : t.re < 0) :
    (((1 / (ch1R (t))) - 1) - (ch1R (t))) = ((eulerF ((Complex.exp ((t / 5))))) / ((Complex.exp ((t / 5))) * (eulerF (((Complex.exp (t)) ^ 5))))) := by sorry
end RamanujanLostNotebook.PartI
