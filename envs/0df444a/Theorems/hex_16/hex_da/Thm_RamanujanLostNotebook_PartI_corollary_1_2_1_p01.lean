-- Prove2me | Theorems.hex_16.hex_da.Thm_RamanujanLostNotebook_PartI_corollary_1_2_1_p01
-- name    : RamanujanLostNotebook.PartI.corollary_1_2_1_p01
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:23:07.664923+00:00
-- url     : https://prove2.me/theorems/16daea17-b679-447a-acde-9fb1672d2d24
-- title:
--   Theta product at residues modulo five
-- statement:
--   Notation: ** means exponentiation; l denotes lambda. f(a,b)=sum over n in Z of a^(n(n+1)/2)*b^(n(n-1)/2); phi(z)=sum over n in Z of z^(n²); psi(z)=sum over n≥0 of z^(n(n+1)/2); e(z)=product over n≥1 of (1-z^n); chi(z)=product over n≥0 of (1+z^(2n+1)); poch(a,z)=product over n≥0 of (1-a*z^n). R(q)=q^(1/5)*poch(q,q⁵)*poch(q⁴,q⁵)/(poch(q²,q⁵)*poch(q³,q⁵)); rr(t) means R(exp(t)) with root exp(t/5). For every complex q with |q|<1. Theta product at residues modulo five. With the definitions below, f(-q,-(q**4))*f(-(q**2),-(q**3)) = e(q)*e(q**5).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Corollary 1.2.1, p. 13, unnumbered.

import Mathlib
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_18.hex_45.Def_RamanujanLostNotebook_PartI_shared_ramanujanTheta

namespace RamanujanLostNotebook.PartI
theorem corollary_1_2_1_p01 (q : ℂ) (hq : ‖q‖ < 1) :
    ((ramanujanTheta ((-q)) ((-(q ^ 4)))) * (ramanujanTheta ((-(q ^ 2))) ((-(q ^ 3))))) = ((eulerF (q)) * (eulerF ((q ^ 5)))) := by sorry
end RamanujanLostNotebook.PartI
