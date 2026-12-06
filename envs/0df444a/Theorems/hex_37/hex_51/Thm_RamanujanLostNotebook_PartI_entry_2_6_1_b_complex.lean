-- Prove2me | Theorems.hex_37.hex_51.Thm_RamanujanLostNotebook_PartI_entry_2_6_1_b_complex
-- name    : RamanujanLostNotebook.PartI.entry_2_6_1_b_complex
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:37:47.621434+00:00
-- url     : https://prove2.me/theorems/375183ea-3b1d-4dfb-8342-d4798e65dc98
-- title:
--   Complex squared relation for R(q^2)
-- statement:
--   Complex squared relation for R(q^2). Entry 2.6.1, component b, printed p.80 / one-based PDF p.90.
--   For every complex z with Re(z)<0 let q=exp(z) and r=exp(z/5). (a;q)_j is the finite product of 1-a*q^k for 0<=k<j; chi(q)=prod_{k>=0}(1+q^(2*k+1)); phi(q)=sum_{j in Z}q^(j^2); G(q)=sum_{j>=0}q^(j^2)/(q;q)_j and H(q)=sum_{j>=0}q^(j^2+j)/(q;q)_j; R(q;r)=r*H(q)/G(q). t1(z)=exp(z/6)*chi(-q)/chi(-q^5), s1(z)=phi(-q)/phi(-q^5); t2(z)=r*chi(-r)/chi(-q^5), s2(z)=phi(-r)/phi(-q^5). All products and sums have arguments in the open unit disk. Assertion, including nonvanishing conclusions: rrG ((Complex.exp z) ^ 2) ≠ 0 ∧
--   thetaChi (-Complex.exp (5 * z)) ≠ 0 ∧
--   let q := Complex.exp z
--   let r := Complex.exp (z / 5)
--   let t := ch02T2 z
--   let Rq2 := ch02R (q ^ 2) (r ^ 2)
--   Rq2 ≠ 0 ∧ t ≠ 0 ∧
--    (2 * t ^ 2 * (1 / Rq2 - Rq2) - (1 - 2 * t + t ^ 3)) ^ 2 =
--    1 - 4 * t - 10 * t ^ 3 - 4 * t ^ 5 + t ^ 6
--   Differs from the printed source: this is the branch-free algebraic companion to Entry 2.6.1, component b, rather than its selected radical or fractional-root formula. The assertion is based on (2.6.8), printed p.80 / PDF p.90. Compatible powers use q=exp(z) and r=exp(z/5) on Re(z)<0. It does not supply the printed root selection. The real formula remains separately recorded; global branch interpretation was confirmed by independent review.
--   Book proof route: Theorem 2.5.1 and Lemma 2.2.1 give the squared relation in the proof of Entry 2.6.1.
--   Numerical evidence: fresh 50-digit evaluations, with products 1200/1800 (4000/6000 at q=-0.8+0.4i), theta indices through 60/90, and RR indices through 100/140. No proof, elaboration or certified tail bound is claimed.
--
--   **Discrepancy from the printed source.** Differs from the printed source: this is the branch-free algebraic companion to Entry 2.6.1, component b, rather than its selected radical or fractional-root formula. The assertion is based on (2.6.8), printed p.80 / PDF p.90. Compatible powers use q=exp(z) and r=exp(z/5) on Re(z)<0. It does not supply the printed root selection. The real formula remains separately recorded; global branch interpretation was confirmed by independent review.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 2, Entry 2.6.1, p. 80, eq. (2.6.8).

import Mathlib
import Definitions.hex_dc.hex_4b.Def_RamanujanLostNotebook_PartI_ch02_ch02R
import Definitions.hex_59.hex_91.Def_RamanujanLostNotebook_PartI_ch02_ch02T2
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_4d.hex_d2.Def_RamanujanLostNotebook_PartI_shared_rrG
import Definitions.hex_3e.hex_0d.Def_RamanujanLostNotebook_PartI_shared_rrH
import Definitions.hex_19.hex_3a.Def_RamanujanLostNotebook_PartI_shared_thetaChi

namespace RamanujanLostNotebook.PartI
theorem entry_2_6_1_b_complex (z : ℂ) (hz : z.re < 0) :
    rrG ((Complex.exp z) ^ 2) ≠ 0 ∧
    thetaChi (-Complex.exp (5 * z)) ≠ 0 ∧
    let q := Complex.exp z
    let r := Complex.exp (z / 5)
    let t := ch02T2 z
    let Rq2 := ch02R (q ^ 2) (r ^ 2)
    Rq2 ≠ 0 ∧ t ≠ 0 ∧
      (2 * t ^ 2 * (1 / Rq2 - Rq2) - (1 - 2 * t + t ^ 3)) ^ 2 =
        1 - 4 * t - 10 * t ^ 3 - 4 * t ^ 5 + t ^ 6 := by sorry
end RamanujanLostNotebook.PartI
