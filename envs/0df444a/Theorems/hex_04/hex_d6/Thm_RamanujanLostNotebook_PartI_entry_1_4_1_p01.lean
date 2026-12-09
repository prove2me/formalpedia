-- Prove2me | Theorems.hex_04.hex_d6.Thm_RamanujanLostNotebook_PartI_entry_1_4_1_p01
-- name    : RamanujanLostNotebook.PartI.entry_1_4_1_p01
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:22:16.186365+00:00
-- url     : https://prove2.me/theorems/04d63e14-18ef-4d4c-829d-c63a6cd7c306
-- title:
--   Factorization with alpha, power 1
-- statement:
--   Notation: ** means exponentiation; l denotes lambda. f(a,b)=sum over n in Z of a^(n(n+1)/2)*b^(n(n-1)/2); phi(z)=sum over n in Z of z^(n²); psi(z)=sum over n≥0 of z^(n(n+1)/2); e(z)=product over n≥1 of (1-z^n); chi(z)=product over n≥0 of (1+z^(2n+1)); poch(a,z)=product over n≥0 of (1-a*z^n). R(q)=q^(1/5)*poch(q,q⁵)*poch(q⁴,q⁵)/(poch(q²,q⁵)*poch(q³,q⁵)); rr(t) means R(exp(t)) with root exp(t/5). sp(a,z) is the product of principal sqrt(1-a*z^n); sr(t)=exp(t/10)*sp(q,q⁵)*sp(q⁴,q⁵)/(sp(q²,q⁵)*sp(q³,q⁵)), the coherent square root of R(q). quad(z,c,step,start)=product over j≥0 of (1+c*z^(start+step*j)+z^(2*(start+step*j))). r=exp(t/5). alpha=(1-sqrt(5))/2. For every complex t with Re(t)<0, set q=exp(t) and use q^a=exp(a*t). Factorization with alpha, power 1. With the definitions below, (1/sr(t))**1-(alpha*sr(t))**1 = exp(-t*1/10)*sp(q,q)/sp(q**5,q**5)/quad(r,alpha,1,1)**1. The displayed infinite quadratic products, and reciprocal products where used, converge. Differs from the printed source: square roots are factorwise analytic roots normalized at q=0, rather than independent principal roots of the completed products; this is our explicit continuation convention. Differs from the printed source: we write q=exp(t), Re(t)<0, and q^a=exp(a*t), explicitly choosing the coherent fractional powers implicit in the print; R is represented by product (1.1.2); the continued-fraction connection is quoted from Rogers and is not stated here under the binding scope ruling. This is our representation choice. The independent pre-compile audit confirms the print and typed form agree on their common domain: printed maximum scaled residual 4.39e-61 (60 agreeing decimal digits), typed maximum scaled residual 4.39e-61 (60 agreeing decimal digits).
--
--   **Discrepancy from the printed source.** Differs from the printed source: square roots are factorwise analytic roots normalized at q=0, rather than independent principal roots of the completed products; this is our explicit continuation convention. Differs from the printed source: we write q=exp(t), Re(t)<0, and q^a=exp(a*t), explicitly choosing the coherent fractional powers implicit in the print; R is represented by product (1.1.2); the continued-fraction connection is quoted from Rogers and is not stated here under the binding scope ruling. This is our representation choice. The independent pre-compile audit confirms the print and typed form agree on their common domain: printed maximum scaled residual 4.39e-61 (60 agreeing decimal digits), typed maximum scaled residual 4.39e-61 (60 agreeing decimal digits).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Entry 1.4.1, p. 21, eq. (1.4.1).

import Mathlib
import Definitions.hex_0e.hex_f7.Def_RamanujanLostNotebook_PartI_ch01_ch1QuadraticProduct
import Definitions.hex_07.hex_f3.Def_RamanujanLostNotebook_PartI_ch01_ch1SqrtPoch
import Definitions.hex_90.hex_18.Def_RamanujanLostNotebook_PartI_ch01_ch1SqrtR
import Definitions.hex_e0.hex_07.Def_RamanujanLostNotebook_PartI_ch01_ch1SquareRoot

namespace RamanujanLostNotebook.PartI
theorem entry_1_4_1_p01 (t : ℂ) (ht : t.re < 0) :
    Multipliable (fun n : ℕ => 1 / (1 + (((1 - Real.sqrt 5) / 2 : ℝ) : ℂ) * (Complex.exp ((t / 5))) ^ (1 + 1 * n) + (Complex.exp ((t / 5))) ^ (2 * (1 + 1 * n))) ^ 1) ∧
    (Multipliable (fun n : ℕ => (1 + (((1 - Real.sqrt 5) / 2 : ℝ) : ℂ) * (Complex.exp ((t / 5))) ^ (1 + 1 * n) + (Complex.exp ((t / 5))) ^ (2 * (1 + 1 * n)))) ∧
    ((((1 / (ch1SqrtR (t))) ^ 1) - (((((1 - Real.sqrt 5) / 2 : ℝ) : ℂ) * (ch1SqrtR (t))) ^ 1)) = ((((Complex.exp ((((-t) * 1) / 10))) * (ch1SqrtPoch ((Complex.exp (t))) ((Complex.exp (t))))) / (ch1SqrtPoch (((Complex.exp (t)) ^ 5)) (((Complex.exp (t)) ^ 5)))) / ((ch1QuadraticProduct ((Complex.exp ((t / 5)))) ((((1 - Real.sqrt 5) / 2 : ℝ) : ℂ)) (1) (1)) ^ 1)))) := by sorry
end RamanujanLostNotebook.PartI
