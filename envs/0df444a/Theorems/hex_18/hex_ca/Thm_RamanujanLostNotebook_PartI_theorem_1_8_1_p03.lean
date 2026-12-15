-- Prove2me | Theorems.hex_18.hex_ca.Thm_RamanujanLostNotebook_PartI_theorem_1_8_1_p03
-- name    : RamanujanLostNotebook.PartI.theorem_1_8_1_p03
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:23:02.609994+00:00
-- url     : https://prove2.me/theorems/18cab49f-093e-4c09-8266-ddb7fef5a21a
-- title:
--   Editorial mu product identity 2
-- statement:
--   Notation: ** means exponentiation; l denotes lambda. f(a,b)=sum over n in Z of a^(n(n+1)/2)*b^(n(n-1)/2); phi(z)=sum over n in Z of z^(n²); psi(z)=sum over n≥0 of z^(n(n+1)/2); e(z)=product over n≥1 of (1-z^n); chi(z)=product over n≥0 of (1+z^(2n+1)); poch(a,z)=product over n≥0 of (1-a*z^n). R(q)=q^(1/5)*poch(q,q⁵)*poch(q⁴,q⁵)/(poch(q²,q⁵)*poch(q³,q⁵)); rr(t) means R(exp(t)) with root exp(t/5). u=R(q). w=R(q⁴). mu=u*w. For every complex t with Re(t)<0, set q=exp(t) and use q^a=exp(a*t). Editorial mu product identity 2. With the definitions below, (mu/(1-mu)**2)**5*(1-3*mu+mu**2)/(1+2*mu+mu**2) = q**5/chi(q**5)**24. Require these displayed denominators nonzero: 1-mu, 1+2*mu+mu**2. Differs from the printed source: the tau parameter with Im(tau)>0 is written as t=2*pi*i*tau with Re(t)<0; this is a bijective change of parameter. Differs from the printed source: we write q=exp(t), Re(t)<0, and q^a=exp(a*t), explicitly choosing the coherent fractional powers implicit in the print; R is represented by product (1.1.2); the continued-fraction connection is quoted from Rogers and is not stated here under the binding scope ruling. This is our representation choice. Differs from the printed source: we require nonzero displayed denominators (1-mu, 1+2*mu+mu**2); these regular-locus conditions are our explicit safeguards against totalized division. The independent pre-compile audit confirms the print and typed form agree on their common domain: printed maximum scaled residual 8.33e-80 (79 agreeing decimal digits), typed maximum scaled residual 8.33e-80 (79 agreeing decimal digits).
--
--   **Discrepancy from the printed source.** Differs from the printed source: the tau parameter with Im(tau)>0 is written as t=2*pi*i*tau with Re(t)<0; this is a bijective change of parameter. Differs from the printed source: we write q=exp(t), Re(t)<0, and q^a=exp(a*t), explicitly choosing the coherent fractional powers implicit in the print; R is represented by product (1.1.2); the continued-fraction connection is quoted from Rogers and is not stated here under the binding scope ruling. This is our representation choice. Differs from the printed source: we require nonzero displayed denominators (1-mu, 1+2*mu+mu**2); these regular-locus conditions are our explicit safeguards against totalized division. The independent pre-compile audit confirms the print and typed form agree on their common domain: printed maximum scaled residual 8.33e-80 (79 agreeing decimal digits), typed maximum scaled residual 8.33e-80 (79 agreeing decimal digits).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Theorem 1.8.1, p. 39, row 2, first equality.

import Mathlib
import Definitions.hex_46.hex_5b.Def_RamanujanLostNotebook_PartI_ch01_ch1R
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_19.hex_3a.Def_RamanujanLostNotebook_PartI_shared_thetaChi

namespace RamanujanLostNotebook.PartI
theorem theorem_1_8_1_p03 (t : ℂ) (ht : t.re < 0) (hden1 : (1 - ((ch1R (t)) * (ch1R ((4 * t))))) ≠ 0) (hden2 : ((1 + (2 * ((ch1R (t)) * (ch1R ((4 * t)))))) + (((ch1R (t)) * (ch1R ((4 * t)))) ^ 2)) ≠ 0) :
    ((((((ch1R (t)) * (ch1R ((4 * t)))) / ((1 - ((ch1R (t)) * (ch1R ((4 * t))))) ^ 2)) ^ 5) * ((1 - (3 * ((ch1R (t)) * (ch1R ((4 * t)))))) + (((ch1R (t)) * (ch1R ((4 * t)))) ^ 2))) / ((1 + (2 * ((ch1R (t)) * (ch1R ((4 * t)))))) + (((ch1R (t)) * (ch1R ((4 * t)))) ^ 2))) = (((Complex.exp (t)) ^ 5) / ((thetaChi (((Complex.exp (t)) ^ 5))) ^ 24)) := by sorry
end RamanujanLostNotebook.PartI
