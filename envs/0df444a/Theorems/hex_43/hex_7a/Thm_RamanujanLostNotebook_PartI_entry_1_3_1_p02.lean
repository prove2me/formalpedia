-- Prove2me | Theorems.hex_43.hex_7a.Thm_RamanujanLostNotebook_PartI_entry_1_3_1_p02
-- name    : RamanujanLostNotebook.PartI.entry_1_3_1_p02
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:21:51.866445+00:00
-- url     : https://prove2.me/theorems/437a1377-b668-4e92-ba39-3ff32ed9674c
-- title:
--   Weighted bilateral theta sum 2
-- statement:
--   Notation: ** means exponentiation; l denotes lambda. f(a,b)=sum over n in Z of a^(n(n+1)/2)*b^(n(n-1)/2); phi(z)=sum over n in Z of z^(n²); psi(z)=sum over n≥0 of z^(n(n+1)/2); e(z)=product over n≥1 of (1-z^n); chi(z)=product over n≥0 of (1+z^(2n+1)); poch(a,z)=product over n≥0 of (1-a*z^n). R(q)=q^(1/5)*poch(q,q⁵)*poch(q⁴,q⁵)/(poch(q²,q⁵)*poch(q³,q⁵)); rr(t) means R(exp(t)) with root exp(t/5). r=exp(t/5). u=R(q). For every complex t with Re(t)<0, set q=exp(t) and use q^a=exp(a*t). The bilateral series with term (-1)^n*(10n+1)*q^(n*(5n+1)/2) converges absolutely and sums to (1/u**3-3*u**2)*r**3*e(q**5)**3. Differs from the printed source: we write q=exp(t), Re(t)<0, and q^a=exp(a*t), explicitly choosing the coherent fractional powers implicit in the print; R is represented by product (1.1.2); the continued-fraction connection is quoted from Rogers and is not stated here under the binding scope ruling. This is our representation choice. The independent pre-compile audit confirms the print and typed form agree on their common domain: printed maximum scaled residual 1.13e-79 (78 agreeing decimal digits), typed maximum scaled residual 1.13e-79 (78 agreeing decimal digits).
--
--   **Discrepancy from the printed source.** Differs from the printed source: we write q=exp(t), Re(t)<0, and q^a=exp(a*t), explicitly choosing the coherent fractional powers implicit in the print; R is represented by product (1.1.2); the continued-fraction connection is quoted from Rogers and is not stated here under the binding scope ruling. This is our representation choice. The independent pre-compile audit confirms the print and typed form agree on their common domain: printed maximum scaled residual 1.13e-79 (78 agreeing decimal digits), typed maximum scaled residual 1.13e-79 (78 agreeing decimal digits).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Entry 1.3.1, p. 19, eq. (1.3.2).

import Mathlib
import Definitions.hex_46.hex_5b.Def_RamanujanLostNotebook_PartI_ch01_ch1R
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf

namespace RamanujanLostNotebook.PartI
theorem entry_1_3_1_p02 (t : ℂ) (ht : t.re < 0) :
    HasSum (fun n : ℤ => (-1 : ℂ) ^ n * ((10 * n + 1 : ℤ) : ℂ) * (Complex.exp t) ^ (n * (5 * n + 1) / 2).toNat) ((((1 / ((ch1R (t)) ^ 3)) - (3 * ((ch1R (t)) ^ 2))) * ((Complex.exp ((t / 5))) ^ 3)) * ((eulerF (((Complex.exp (t)) ^ 5))) ^ 3)) := by sorry
end RamanujanLostNotebook.PartI
