-- Prove2me | Theorems.hex_01.hex_1b.Thm_RamanujanLostNotebook_PartI_lemma_15_6_1
-- name    : RamanujanLostNotebook.PartI.lemma_15_6_1
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:23:31.475926+00:00
-- url     : https://prove2.me/theorems/011bab0d-b801-42c2-89ed-594310d29ec2
-- title:
--   Differential equation for lambda
-- statement:
--   F(q)=f(-q)=(q;q)_∞ on the real line, via the approved complex Euler product. For |q|<1 the product has its classical convergent value; it is positive for 0≤q<1. Endpoint q=1 is zero and is used only at a measure-zero integration endpoint. Source (15.2.4), p.329. λ(q)=q F(q⁵)^6/F(q)^6, (15.6.2), p.342; λ>0 for 0<q<1. For 0<q<1, qλ′(q)=√q F(q)^2F(q⁵)^2√(125λ(q)^3+22λ(q)^2+λ(q)). Differs from the printed source: The real domain and the positive real roots are explicit; the source leaves them implicit. Infinite-product denominators cannot vanish inside 0<q<1. Independent pre-compile audit (80-digit working precision) confirms this source interpretation; its normalized residual for the retained formula is 2.06e-81. This is numerical evidence, not a proof.
--
--   **Discrepancy from the printed source.** The real domain and the positive real roots are explicit; the source leaves them implicit. Infinite-product denominators cannot vanish inside 0<q<1. Independent pre-compile audit (80-digit working precision) confirms this source interpretation; its normalized residual for the retained formula is 2.06e-81. This is numerical evidence, not a proof.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 15, Lemma 15.6.1, p. 342, eq. (15.6.3).

import Mathlib
import Definitions.hex_41.hex_d6.Def_RamanujanLostNotebook_PartI_ch15_ch15F
import Definitions.hex_04.hex_23.Def_RamanujanLostNotebook_PartI_ch15_ch15Lambda
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
open MeasureTheory

namespace RamanujanLostNotebook.PartI
theorem lemma_15_6_1 (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    HasDerivAt ch15Lambda
      (Real.sqrt q * ch15F q ^ 2 * ch15F (q ^ 5) ^ 2 *
        Real.sqrt (125 * ch15Lambda q ^ 3 + 22 * ch15Lambda q ^ 2 + ch15Lambda q) / q) q := by sorry
end RamanujanLostNotebook.PartI
