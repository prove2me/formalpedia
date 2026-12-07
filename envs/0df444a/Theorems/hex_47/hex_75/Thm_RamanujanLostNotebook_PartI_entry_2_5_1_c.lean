-- Prove2me | Theorems.hex_47.hex_75.Thm_RamanujanLostNotebook_PartI_entry_2_5_1_c
-- name    : RamanujanLostNotebook.PartI.entry_2_5_1_c
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:37:19.757775+00:00
-- url     : https://prove2.me/theorems/47753c55-3a9f-4a97-885a-411155e362fb
-- title:
--   Theta and eta quotient identity
-- statement:
--   Define (a;q)_j=prod_{0<=k<j}(1-a*q^k); (a;q)_infinity=prod_{k>=0}(1-a*q^k); phi(q)=sum_{j in Z}q^(j^2); psi(q)=sum_{j>=0}q^(j(j+1)/2); F(q)=(q;q)_infinity, representing the book f(-q); chi(q)=(-q;q^2)_infinity; t1(z)=exp(z/6)*chi(-exp(z))/chi(-exp(5*z)); s1(z)=phi(-exp(z))/phi(-exp(5*z)). All sums and products are on the indicated convergent domains. Theta and eta quotient identity. Entry 2.5.1, component c, printed p.76 / one-based PDF p.86.
--   Domain/quantifiers: (z : ℂ) (hz : z.re < 0).
--   Assertion (with the definitions above): let q0 : ℂ := Complex.exp (z); ((Complex.exp ((z / 2)) * thetaPsi ((q0 ^ 5)))) ≠ 0 ∧ (thetaPhi ((-Complex.exp ((5 * z))))) ≠ 0 ∧ (thetaChi ((-Complex.exp ((5 * z))))) ≠ 0 ∧ ((ch02T1 (z) ^ 3)) ≠ 0 ∧ (thetaPsi (q0) / (Complex.exp ((z / 2)) * thetaPsi ((q0 ^ 5)))) = (ch02S1 (z) / (ch02T1 (z) ^ 3)) . Differs from the printed source: fractional q-powers use one logarithmic parameter z with Re(z)<0 and q=exp(z); q=0 is excluded where it makes a denominator vanish. This fixes compatible branches rather than choosing unrelated roots.
--
--   **Discrepancy from the printed source.** Differs from the printed source: fractional q-powers use one logarithmic parameter z with Re(z)<0 and q=exp(z); q=0 is excluded where it makes a denominator vanish. This fixes compatible branches rather than choosing unrelated roots.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 2, Entry 2.5.1, p. 76.

import Mathlib
import Definitions.hex_a2.hex_e0.Def_RamanujanLostNotebook_PartI_ch02_ch02S1
import Definitions.hex_44.hex_7f.Def_RamanujanLostNotebook_PartI_ch02_ch02T1
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_19.hex_3a.Def_RamanujanLostNotebook_PartI_shared_thetaChi
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi
import Definitions.hex_24.hex_2d.Def_RamanujanLostNotebook_PartI_shared_thetaPsi

namespace RamanujanLostNotebook.PartI
theorem entry_2_5_1_c (z : ℂ) (hz : z.re < 0) :
    let q0 : ℂ := Complex.exp (z);
    ((Complex.exp ((z / 2)) * thetaPsi ((q0 ^ 5)))) ≠ 0 ∧
    (thetaPhi ((-Complex.exp ((5 * z))))) ≠ 0 ∧
    (thetaChi ((-Complex.exp ((5 * z))))) ≠ 0 ∧
    ((ch02T1 (z) ^ 3)) ≠ 0 ∧
    (thetaPsi (q0) / (Complex.exp ((z / 2)) * thetaPsi ((q0 ^ 5)))) =
      (ch02S1 (z) / (ch02T1 (z) ^ 3)) := by sorry
end RamanujanLostNotebook.PartI
