-- Prove2me | Theorems.hex_3d.hex_a0.Thm_RamanujanLostNotebook_PartI_entry_1_9_1_p09
-- name    : RamanujanLostNotebook.PartI.entry_1_9_1_p09
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:22:24.597236+00:00
-- url     : https://prove2.me/theorems/3da05042-74e9-4ff0-8c4a-266827a0fcf7
-- title:
--   U1, V1 dissection component 9
-- statement:
--   Notation: ** means exponentiation; l denotes lambda. f(a,b)=sum over n in Z of a^(n(n+1)/2)*b^(n(n-1)/2); phi(z)=sum over n in Z of z^(n²); psi(z)=sum over n≥0 of z^(n(n+1)/2); e(z)=product over n≥1 of (1-z^n); chi(z)=product over n≥0 of (1+z^(2n+1)); poch(a,z)=product over n≥0 of (1-a*z^n). R(q)=q^(1/5)*poch(q,q⁵)*poch(q⁴,q⁵)/(poch(q²,q⁵)*poch(q³,q⁵)); rr(t) means R(exp(t)) with root exp(t/5). r=exp(t/5). L1=phi(-q)/phi(-q⁵). U1=-2*r*f(-q³,-q⁷)/phi(-q⁵). V1=2*r⁴*f(-q,-q⁹)/phi(-q⁵). Here r=q^(1/5), u=R(q), v=R(q²), w=R(q⁴), and x=R(q^(1/2)). For every real q with 0<q<1, take t=log(q) and positive real fractional powers. U1, V1 dissection component 9. With the definitions below, U1**5+V1**5 = (L1**2-1)**3-2*L1**2*(L1**2-1)+10*(L1**2-1). Differs from the printed source: p.39 describes Entry 1.9.1 as the editors’ modified and completed version of incomplete manuscript formulas; we state that completion. Differs from the printed source: U,V are independently defined by theta expressions in the proof, (1.9.10)–(1.9.11) or (1.9.26), so the first displayed specifications become substantive identities. Differs from the printed source: the Location Guide lists eight parts, but the body has nine separate equalities, including the initial theta dissection and the unnumbered U*V relation; we retain all nine. Differs from the printed source: the entry heading does not give a q-domain; we make 0<q<1 explicit, following the positive-real root and small-q branch selection used in the surrounding proof. No assertion for unspecified complex radical branches is made. The independent pre-compile audit confirms the book's displayed editorial formula and typed form agree: printed maximum scaled residual 4.53e-81 (80 agreeing decimal digits), typed maximum scaled residual 4.53e-81 (80 agreeing decimal digits).
--
--   **Discrepancy from the printed source.** Differs from the printed source: p.39 describes Entry 1.9.1 as the editors’ modified and completed version of incomplete manuscript formulas; we state that completion. Differs from the printed source: U,V are independently defined by theta expressions in the proof, (1.9.10)–(1.9.11) or (1.9.26), so the first displayed specifications become substantive identities. Differs from the printed source: the Location Guide lists eight parts, but the body has nine separate equalities, including the initial theta dissection and the unnumbered U*V relation; we retain all nine. Differs from the printed source: the entry heading does not give a q-domain; we make 0<q<1 explicit, following the positive-real root and small-q branch selection used in the surrounding proof. No assertion for unspecified complex radical branches is made. The independent pre-compile audit confirms the book's displayed editorial formula and typed form agree: printed maximum scaled residual 4.53e-81 (80 agreeing decimal digits), typed maximum scaled residual 4.53e-81 (80 agreeing decimal digits).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Entry 1.9.1, p. 40, eq. (1.9.8).

import Mathlib
import Definitions.hex_18.hex_45.Def_RamanujanLostNotebook_PartI_shared_ramanujanTheta
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi

namespace RamanujanLostNotebook.PartI
theorem entry_1_9_1_p09 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    ((((((-2) * (Complex.exp (((Real.log q : ℂ) / 5)))) * (ramanujanTheta ((-((q : ℂ) ^ 3))) ((-((q : ℂ) ^ 7))))) / (thetaPhi ((-((q : ℂ) ^ 5))))) ^ 5) + ((((2 * ((Complex.exp (((Real.log q : ℂ) / 5))) ^ 4)) * (ramanujanTheta ((-(q : ℂ))) ((-((q : ℂ) ^ 9))))) / (thetaPhi ((-((q : ℂ) ^ 5))))) ^ 5)) = (((((((thetaPhi ((-(q : ℂ)))) / (thetaPhi ((-((q : ℂ) ^ 5))))) ^ 2) - 1) ^ 3) - ((2 * (((thetaPhi ((-(q : ℂ)))) / (thetaPhi ((-((q : ℂ) ^ 5))))) ^ 2)) * ((((thetaPhi ((-(q : ℂ)))) / (thetaPhi ((-((q : ℂ) ^ 5))))) ^ 2) - 1))) + (10 * ((((thetaPhi ((-(q : ℂ)))) / (thetaPhi ((-((q : ℂ) ^ 5))))) ^ 2) - 1))) := by sorry
end RamanujanLostNotebook.PartI
