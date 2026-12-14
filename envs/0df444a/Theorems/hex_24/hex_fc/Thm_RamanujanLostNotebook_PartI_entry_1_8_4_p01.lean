-- Prove2me | Theorems.hex_24.hex_fc.Thm_RamanujanLostNotebook_PartI_entry_1_8_4_p01
-- name    : RamanujanLostNotebook.PartI.entry_1_8_4_p01
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:22:23.272727+00:00
-- url     : https://prove2.me/theorems/24fc63c2-598b-479d-b481-d9718826c525
-- title:
--   Fourth-power argument from k
-- statement:
--   Notation: ** means exponentiation; l denotes lambda. f(a,b)=sum over n in Z of a^(n(n+1)/2)*b^(n(n-1)/2); phi(z)=sum over n in Z of z^(n²); psi(z)=sum over n≥0 of z^(n(n+1)/2); e(z)=product over n≥1 of (1-z^n); chi(z)=product over n≥0 of (1+z^(2n+1)); poch(a,z)=product over n≥0 of (1-a*z^n). R(q)=q^(1/5)*poch(q,q⁵)*poch(q⁴,q⁵)/(poch(q²,q⁵)*poch(q³,q⁵)); rr(t) means R(exp(t)) with root exp(t/5). sqrt and root 3 are principal complex roots (positive on positive real inputs); rpow of positive real quantities takes the positive real value. u=R(q). v=R(q²). w=R(q⁴). k=u*v². For every real q with 0<q<1, take t=log(q) and positive real fractional powers, with k=R(q)R(q²)²≤sqrt(5)-2. Fourth-power argument from k. With the definitions below, w = rpow((1-k)/(1+k),1/10)*2*rpow(k,4/5)/(sqrt(1-k**2)+sqrt(1-4*k-k**2)). Differs from the printed source: the factor ((1-k)/(1+k))^(1/10), absent from the notebook according to p.37, is included as corrected by the book’s authors. We also explicitly retain the k bound used to select real radicals in the preceding entry. Differs from the printed source: the k≤sqrt(5)-2 condition of Entry 1.8.2 is explicit here as well, specifying the real-radical locus used by the surrounding argument. Differs from the printed source: the entry heading does not give a q-domain; we make 0<q<1 explicit, following the positive-real root and small-q branch selection used in the surrounding proof. No assertion for unspecified complex radical branches is made. The independent pre-compile audit confirms the book's displayed editorial formula and typed form agree: printed maximum scaled residual 1.27e-80 (79 agreeing decimal digits), typed maximum scaled residual 1.27e-80 (79 agreeing decimal digits).
--
--   **Discrepancy from the printed source.** Differs from the printed source: the factor ((1-k)/(1+k))^(1/10), absent from the notebook according to p.37, is included as corrected by the book’s authors. We also explicitly retain the k bound used to select real radicals in the preceding entry. Differs from the printed source: the k≤sqrt(5)-2 condition of Entry 1.8.2 is explicit here as well, specifying the real-radical locus used by the surrounding argument. Differs from the printed source: the entry heading does not give a q-domain; we make 0<q<1 explicit, following the positive-real root and small-q branch selection used in the surrounding proof. No assertion for unspecified complex radical branches is made. The independent pre-compile audit confirms the book's displayed editorial formula and typed form agree: printed maximum scaled residual 1.27e-80 (79 agreeing decimal digits), typed maximum scaled residual 1.27e-80 (79 agreeing decimal digits).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Entry 1.8.4, p. 37, unnumbered.

import Mathlib
import Definitions.hex_46.hex_5b.Def_RamanujanLostNotebook_PartI_ch01_ch1R
import Definitions.hex_e0.hex_07.Def_RamanujanLostNotebook_PartI_ch01_ch1SquareRoot
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf

namespace RamanujanLostNotebook.PartI
theorem entry_1_8_4_p01 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) (hk : ((ch1R ((Real.log q : ℂ))) * ((ch1R ((2 * (Real.log q : ℂ)))) ^ 2)).re ≤ Real.sqrt 5 - 2) :
    (ch1R ((4 * (Real.log q : ℂ)))) = (((((Real.rpow (((1 - ((ch1R ((Real.log q : ℂ))) * ((ch1R ((2 * (Real.log q : ℂ)))) ^ 2))) / (1 + ((ch1R ((Real.log q : ℂ))) * ((ch1R ((2 * (Real.log q : ℂ)))) ^ 2))))).re ((1 / 10) : ℝ) : ℝ) : ℂ) * 2) * ((Real.rpow (((ch1R ((Real.log q : ℂ))) * ((ch1R ((2 * (Real.log q : ℂ)))) ^ 2))).re ((4 / 5) : ℝ) : ℝ) : ℂ)) / ((ch1SquareRoot ((1 - (((ch1R ((Real.log q : ℂ))) * ((ch1R ((2 * (Real.log q : ℂ)))) ^ 2)) ^ 2)))) + (ch1SquareRoot (((1 - (4 * ((ch1R ((Real.log q : ℂ))) * ((ch1R ((2 * (Real.log q : ℂ)))) ^ 2)))) - (((ch1R ((Real.log q : ℂ))) * ((ch1R ((2 * (Real.log q : ℂ)))) ^ 2)) ^ 2)))))) := by sorry
end RamanujanLostNotebook.PartI
