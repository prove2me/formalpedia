-- Prove2me | Theorems.hex_16.hex_4e.Thm_RamanujanLostNotebook_PartI_entry_2_6_2_c_complex
-- name    : RamanujanLostNotebook.PartI.entry_2_6_2_c_complex
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:38:04.981623+00:00
-- url     : https://prove2.me/theorems/164e4462-3830-4ba7-b912-0a8b2be05a54
-- title:
--   Complex polynomial for k
-- statement:
--   Complex polynomial for k. Entry 2.6.2, component c, printed p.82 / one-based PDF p.92.
--   For every complex z with Re(z)<0 let q=exp(z) and r=exp(z/5). (a;q)_j is the finite product of 1-a*q^k for 0<=k<j; chi(q)=prod_{k>=0}(1+q^(2*k+1)); phi(q)=sum_{j in Z}q^(j^2); G(q)=sum_{j>=0}q^(j^2)/(q;q)_j and H(q)=sum_{j>=0}q^(j^2+j)/(q;q)_j; R(q;r)=r*H(q)/G(q). t1(z)=exp(z/6)*chi(-q)/chi(-q^5), s1(z)=phi(-q)/phi(-q^5); t2(z)=r*chi(-r)/chi(-q^5), s2(z)=phi(-r)/phi(-q^5). All products and sums have arguments in the open unit disk. Assertion, including nonvanishing conclusions: rrG (Complex.exp z) ≠ 0 ∧
--   rrG ((Complex.exp z) ^ 2) ≠ 0 ∧
--   thetaChi (-Complex.exp (5 * z)) ≠ 0 ∧
--   let q := Complex.exp z
--   let r := Complex.exp (z / 5)
--   let Rq := ch02R q r
--   let Rq2 := ch02R (q ^ 2) (r ^ 2)
--   let k := Rq * Rq2 ^ 2
--   let t := ch02T1 z
--   t ^ 6 * (1 - k ^ 2) ^ 2 -
--    (1 - t ^ 6) * k * (1 - k ^ 2) + 4 * k ^ 2 = 0
--   Differs from the printed source: this is the branch-free algebraic companion to Entry 2.6.2, component c, rather than its selected radical or fractional-root formula. The assertion is based on (2.6.20), printed p.82 / PDF p.92. Compatible powers use q=exp(z) and r=exp(z/5) on Re(z)<0. It does not supply the printed root selection. The real formula remains separately recorded; global branch interpretation was confirmed by independent review.
--   Book proof route: Fifth powers of (2.6.16) and elimination using (2.6.19)-(2.6.26) give the displayed polynomial.
--   Numerical evidence: fresh 50-digit evaluations, with products 1200/1800 (4000/6000 at q=-0.8+0.4i), theta indices through 60/90, and RR indices through 100/140. No proof, elaboration or certified tail bound is claimed.
--
--   **Discrepancy from the printed source.** Differs from the printed source: this is the branch-free algebraic companion to Entry 2.6.2, component c, rather than its selected radical or fractional-root formula. The assertion is based on (2.6.20), printed p.82 / PDF p.92. Compatible powers use q=exp(z) and r=exp(z/5) on Re(z)<0. It does not supply the printed root selection. The real formula remains separately recorded; global branch interpretation was confirmed by independent review.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 2, Entry 2.6.2, p. 82, eq. (2.6.20).

import Mathlib
import Definitions.hex_dc.hex_4b.Def_RamanujanLostNotebook_PartI_ch02_ch02R
import Definitions.hex_44.hex_7f.Def_RamanujanLostNotebook_PartI_ch02_ch02T1
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_4d.hex_d2.Def_RamanujanLostNotebook_PartI_shared_rrG
import Definitions.hex_3e.hex_0d.Def_RamanujanLostNotebook_PartI_shared_rrH
import Definitions.hex_19.hex_3a.Def_RamanujanLostNotebook_PartI_shared_thetaChi

namespace RamanujanLostNotebook.PartI
theorem entry_2_6_2_c_complex (z : ℂ) (hz : z.re < 0) :
    rrG (Complex.exp z) ≠ 0 ∧
    rrG ((Complex.exp z) ^ 2) ≠ 0 ∧
    thetaChi (-Complex.exp (5 * z)) ≠ 0 ∧
    let q := Complex.exp z
    let r := Complex.exp (z / 5)
    let Rq := ch02R q r
    let Rq2 := ch02R (q ^ 2) (r ^ 2)
    let k := Rq * Rq2 ^ 2
    let t := ch02T1 z
    t ^ 6 * (1 - k ^ 2) ^ 2 -
      (1 - t ^ 6) * k * (1 - k ^ 2) + 4 * k ^ 2 = 0 := by sorry
end RamanujanLostNotebook.PartI
