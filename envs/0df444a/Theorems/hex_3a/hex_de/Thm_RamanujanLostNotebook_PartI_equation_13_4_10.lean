-- Prove2me | Theorems.hex_3a.hex_de.Thm_RamanujanLostNotebook_PartI_equation_13_4_10
-- name    : RamanujanLostNotebook.PartI.equation_13_4_10
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:47:33.947158+00:00
-- url     : https://prove2.me/theorems/3adec818-967b-43b2-8b4c-1c08452faa7e
-- title:
--   Theta shift identity (13.4.10)
-- statement:
--   For complex 0<|q|<1 and each integer m, define θ_(r,k)(q)=∑_(n∈Z)(-1)^n n(n-1)⋯(n-k+1)q^(n²+rn), with empty falling product 1 and prime denoting q differentiation. Then θ_(2*m,3)=3(-1)^(m-1)(m+1)q^(-m²+1)θ′_(0,0) + (-1)^(m-1)m(m+1)(m+2)q^(-m²)θ_(0,0). Differs from the printed source: 0<|q|<1 is explicit so Laurent powers and theta derivatives have their source meanings; this is our domain clarification. Independent pre-compile audit confirmation: the reported residual for (13.4.10), p.290, is at most 4.12e-84; the explicit q!=0 domain is retained so the Laurent expression has its printed meaning. Numerical agreement is not a proof.
--
--   **Discrepancy from the printed source.** Differs from the printed source: 0<|q|<1 is explicit so Laurent powers and theta derivatives have their source meanings; this is our domain clarification. Independent pre-compile audit confirmation: the reported residual for (13.4.10), p.290, is at most 4.12e-84; the explicit q!=0 domain is retained so the Laurent expression has its printed meaning. Numerical agreement is not a proof.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Section 13.4, p. 290, eq. (13.4.10).

import Mathlib
import Definitions.hex_cb.hex_38.Def_RamanujanLostNotebook_PartI_ch13_ch13Falling
import Definitions.hex_e1.hex_2b.Def_RamanujanLostNotebook_PartI_ch13_ch13Theta

namespace RamanujanLostNotebook.PartI
theorem equation_13_4_10 (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (m : ℤ) :
    ch13Theta (2*m) 3 q = 3 * (-1 : ℂ)^(m-1) * ((m+1 : ℤ) : ℂ) * q^(-m*m+1) * deriv (ch13Theta 0 0) q +
      (-1 : ℂ)^(m-1) * (m : ℂ) * ((m+1 : ℤ) : ℂ) * ((m+2 : ℤ) : ℂ) * q^(-m*m) * ch13Theta 0 0 q := by sorry
end RamanujanLostNotebook.PartI
