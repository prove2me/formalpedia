-- Prove2me | Theorems.hex_18.hex_46.Thm_RamanujanLostNotebook_PartI_lemma_15_9_4
-- name    : RamanujanLostNotebook.PartI.lemma_15_9_4
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:22:26.92729+00:00
-- url     : https://prove2.me/theorems/18465ca9-61b7-46e8-acd2-766c62e4ba68
-- title:
--   Differential equation on the increasing order-thirty-five branch
-- statement:
--   F(q)=f(-q)=(q;q)_∞ on the real line, via the approved complex Euler product. For |q|<1 the product has its classical convergent value; it is positive for 0≤q<1. Endpoint q=1 is zero and is used only at a measure-zero integration endpoint. Source (15.2.4), p.329. v(q) of (15.9.1), p.361. The editors replace the squared manuscript parameter by this parameter. The defining products converge and their denominator factors are nonzero for 0<q<1; definitions outside that domain are not source values. For 0<q<e^{-2π/√35}, v₃₅ v₃₅′=qF(q)F(q⁵)F(q⁷)F(q³⁵)√[(1+v₃₅−v₃₅²)(1−5v₃₅−9v₃₅³−5v₃₅⁵−v₃₅⁶)]. Differs from the printed source: The source does not specify the real increasing branch. We require 0<q<exp(-2π/√35); v turns there and the printed positive-square-root formula fails beyond it (q=0.55 is a numerical counterexample). This branch restriction is ours; numerical evidence, not a proof.
--
--   **Discrepancy from the printed source.** The source does not specify the real increasing branch. We require 0<q<exp(-2π/√35); v turns there and the printed positive-square-root formula fails beyond it (q=0.55 is a numerical counterexample). This branch restriction is ours; numerical evidence, not a proof.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 15, Lemma 15.9.4, p. 362, unnumbered.

import Mathlib
import Definitions.hex_41.hex_d6.Def_RamanujanLostNotebook_PartI_ch15_ch15F
import Definitions.hex_09.hex_63.Def_RamanujanLostNotebook_PartI_ch15_ch15V35
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
open MeasureTheory

namespace RamanujanLostNotebook.PartI
theorem lemma_15_9_4 (q : ℝ) (hq0 : 0 < q) (hq1 : q < Real.exp (-2 * Real.pi / Real.sqrt 35)) :
    HasDerivAt ch15V35
      (q * ch15F q * ch15F (q ^ 5) * ch15F (q ^ 7) * ch15F (q ^ 35) *
        Real.sqrt ((1 + ch15V35 q - ch15V35 q ^ 2) *
          (1 - 5 * ch15V35 q - 9 * ch15V35 q ^ 3 - 5 * ch15V35 q ^ 5 - ch15V35 q ^ 6)) /
        ch15V35 q) q := by sorry
end RamanujanLostNotebook.PartI
