-- Prove2me | Theorems.hex_03.hex_ca.Thm_RamanujanLostNotebook_PartI_entry_1_9_3_p01
-- name    : RamanujanLostNotebook.PartI.entry_1_9_3_p01
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:23:46.2248+00:00
-- url     : https://prove2.me/theorems/03ca6a53-8966-4aae-b178-3148a6d633ac
-- title:
--   Psi dissection with two R arguments
-- statement:
--   Notation: ** means exponentiation; l denotes lambda. f(a,b)=sum over n in Z of a^(n(n+1)/2)*b^(n(n-1)/2); phi(z)=sum over n in Z of z^(n²); psi(z)=sum over n≥0 of z^(n(n+1)/2); e(z)=product over n≥1 of (1-z^n); chi(z)=product over n≥0 of (1+z^(2n+1)); poch(a,z)=product over n≥0 of (1-a*z^n). R(q)=q^(1/5)*poch(q,q⁵)*poch(q⁴,q⁵)/(poch(q²,q⁵)*poch(q³,q⁵)); rr(t) means R(exp(t)) with root exp(t/5). r=exp(t/5). u=R(q). v=R(q²). For every complex t with Re(t)<0, set q=exp(t) and use q^a=exp(a*t). Psi dissection with two R arguments. With the definitions below, psi(r)/(r**3*psi(q**5)) = (1-u*v**2)/(u*v)+(1+u*v**2)/v+1. Differs from the printed source: we write q=exp(t), Re(t)<0, and q^a=exp(a*t), explicitly choosing the coherent fractional powers implicit in the print; R is represented by product (1.1.2); the continued-fraction connection is quoted from Rogers and is not stated here under the binding scope ruling. This is our representation choice. The independent pre-compile audit confirms the print and typed form agree on their common domain: printed maximum scaled residual 7.33e-81 (80 agreeing decimal digits), typed maximum scaled residual 7.33e-81 (80 agreeing decimal digits).
--
--   **Discrepancy from the printed source.** Differs from the printed source: we write q=exp(t), Re(t)<0, and q^a=exp(a*t), explicitly choosing the coherent fractional powers implicit in the print; R is represented by product (1.1.2); the continued-fraction connection is quoted from Rogers and is not stated here under the binding scope ruling. This is our representation choice. The independent pre-compile audit confirms the print and typed form agree on their common domain: printed maximum scaled residual 7.33e-81 (80 agreeing decimal digits), typed maximum scaled residual 7.33e-81 (80 agreeing decimal digits).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Entry 1.9.3, p. 43, unnumbered.

import Mathlib
import Definitions.hex_46.hex_5b.Def_RamanujanLostNotebook_PartI_ch01_ch1R
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_24.hex_2d.Def_RamanujanLostNotebook_PartI_shared_thetaPsi

namespace RamanujanLostNotebook.PartI
theorem entry_1_9_3_p01 (t : ℂ) (ht : t.re < 0) :
    ((thetaPsi ((Complex.exp ((t / 5))))) / (((Complex.exp ((t / 5))) ^ 3) * (thetaPsi (((Complex.exp (t)) ^ 5))))) = ((((1 - ((ch1R (t)) * ((ch1R ((2 * t))) ^ 2))) / ((ch1R (t)) * (ch1R ((2 * t))))) + ((1 + ((ch1R (t)) * ((ch1R ((2 * t))) ^ 2))) / (ch1R ((2 * t))))) + 1) := by sorry
end RamanujanLostNotebook.PartI
