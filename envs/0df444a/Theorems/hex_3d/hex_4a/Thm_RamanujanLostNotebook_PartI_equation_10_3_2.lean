-- Prove2me | Theorems.hex_3d.hex_4a.Thm_RamanujanLostNotebook_PartI_equation_10_3_2
-- name    : RamanujanLostNotebook.PartI.equation_10_3_2
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T02:40:23.164223+00:00
-- url     : https://prove2.me/theorems/3d4a7fc7-bc05-42f9-bfb3-382dda625488
-- title:
--   Logarithmic asymptotic of the reciprocal product
-- statement:
--   For real 0<q<1 tending to 1, (1-q)log(1/((q;q^5)_infinity (q^4;q^5)_infinity)) tends to pi²/15, using the real part of the positive real reciprocal product. Differs from the printed source: the unspecified approach q→1 in (10.3.1)/(10.3.2) is read as real q tending to 1 from 0<q<1; the logarithm is the real logarithm (our explicit source-domain interpretation).
--
--   **Discrepancy from the printed source.** Differs from the printed source: the unspecified approach q→1 in (10.3.1)/(10.3.2) is read as real q tending to 1 from 0<q<1; the logarithm is the real logarithm (our explicit source-domain interpretation).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 10, Section 10.3, p. 247, eq. (10.3.2).

import Mathlib
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
open scoped BigOperators

namespace RamanujanLostNotebook.PartI
theorem equation_10_3_2  : Filter.Tendsto
    (fun q : ℝ => (1 - q) * Real.log
      (1 / (qPochInf (q : ℂ) ((q : ℂ) ^ 5) *
        qPochInf ((q : ℂ) ^ 4) ((q : ℂ) ^ 5)) : ℂ).re)
    (nhdsWithin (1 : ℝ) (Set.Ioo 0 1)) (nhds (Real.pi ^ 2 / 15)) := by sorry
end RamanujanLostNotebook.PartI
