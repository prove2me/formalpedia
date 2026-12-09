-- Prove2me | Theorems.hex_11.hex_c2.Thm_RamanujanLostNotebook_PartI_entry_1_7_1_p02
-- name    : RamanujanLostNotebook.PartI.entry_1_7_1_p02
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:22:22.763113+00:00
-- url     : https://prove2.me/theorems/11c2e951-5122-46c9-95d9-cb150fb66503
-- title:
--   Theta refinement 2
-- statement:
--   Notation: ** means exponentiation; l denotes lambda. f(a,b)=sum over n in Z of a^(n(n+1)/2)*b^(n(n-1)/2); phi(z)=sum over n in Z of z^(n²); psi(z)=sum over n≥0 of z^(n(n+1)/2); e(z)=product over n≥1 of (1-z^n); chi(z)=product over n≥0 of (1+z^(2n+1)); poch(a,z)=product over n≥0 of (1-a*z^n). R(q)=q^(1/5)*poch(q,q⁵)*poch(q⁴,q⁵)/(poch(q²,q⁵)*poch(q³,q⁵)); rr(t) means R(exp(t)) with root exp(t/5). r=exp(t/5). w=R(q⁴). For every complex t with Re(t)<0, set q=exp(t) and use q^a=exp(a*t). Theta refinement 2. With the definitions below, phi(q)-phi(q**5) = 2*r*f(q**3,q**7)*w. Differs from the printed source: we write q=exp(t), Re(t)<0, and q^a=exp(a*t), explicitly choosing the coherent fractional powers implicit in the print; R is represented by product (1.1.2); the continued-fraction connection is quoted from Rogers and is not stated here under the binding scope ruling. This is our representation choice. The independent pre-compile audit confirms the print and typed form agree on their common domain: printed maximum scaled residual 1.00e-80 (79 agreeing decimal digits), typed maximum scaled residual 1.00e-80 (79 agreeing decimal digits).
--
--   **Discrepancy from the printed source.** Differs from the printed source: we write q=exp(t), Re(t)<0, and q^a=exp(a*t), explicitly choosing the coherent fractional powers implicit in the print; R is represented by product (1.1.2); the continued-fraction connection is quoted from Rogers and is not stated here under the binding scope ruling. This is our representation choice. The independent pre-compile audit confirms the print and typed form agree on their common domain: printed maximum scaled residual 1.00e-80 (79 agreeing decimal digits), typed maximum scaled residual 1.00e-80 (79 agreeing decimal digits).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Entry 1.7.1, p. 28, eq. (ii).

import Mathlib
import Definitions.hex_46.hex_5b.Def_RamanujanLostNotebook_PartI_ch01_ch1R
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_18.hex_45.Def_RamanujanLostNotebook_PartI_shared_ramanujanTheta
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi

namespace RamanujanLostNotebook.PartI
theorem entry_1_7_1_p02 (t : ℂ) (ht : t.re < 0) :
    ((thetaPhi ((Complex.exp (t)))) - (thetaPhi (((Complex.exp (t)) ^ 5)))) = (((2 * (Complex.exp ((t / 5)))) * (ramanujanTheta (((Complex.exp (t)) ^ 3)) (((Complex.exp (t)) ^ 7)))) * (ch1R ((4 * t)))) := by sorry
end RamanujanLostNotebook.PartI
