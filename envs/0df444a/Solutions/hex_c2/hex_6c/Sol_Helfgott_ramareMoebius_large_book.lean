-- Prove2me | solution 1 for Helfgott.ramareMoebius_large_book
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-13T07:13:42.94564+00:00
-- url     : https://prove2.me/submissions/fb85fb1e-5c21-4aa2-a7b0-019e8fc8349c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_11.hex_4e.Def_RSRH1
import Theorems.hex_7c.hex_de.Thm_Helfgott_mobius003_reduction_book
import Theorems.hex_fa.hex_3f.Thm_Helfgott_psiThetaLog_book
import Theorems.hex_7a.hex_8e.Thm_Helfgott_psiCert_book
import Theorems.hex_b4.hex_34.Thm_Helfgott_mertensSqrt_book
import Theorems.hex_9f.hex_ab.Thm_Helfgott_smallMoebiusSum_book

/-! Upper end of the range: everything above the reach `6·10^5` of hypothesis (m).
The work is factored as in Helfgott's note `mobius003.tex`: the reduction step
(`mobius003_reduction_book`, i.e. `target_L` of the formalization) applied to its
five explicit inputs — (S) Schoenfeld 1976 Theorem 7*, (P) the psi certificate,
(M) Mertens' square-root bound, (m) the small-range Moebius bound, and (RH) the
finite Riemann hypothesis up to height 1894438.5122. -/

open Finset
open scoped ArithmeticFunction.Moebius

theorem solution (x : ℝ) (hx : 11815 ≤ x) (h2 : 600000 ≤ x) :
    |∑ n ∈ Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℝ) / n| ≤ 0.03 / Real.log x :=
  Helfgott.mobius003_reduction_book
    Helfgott.psiThetaLog_book
    Helfgott.psiCert_book
    Helfgott.mertensSqrt_book
    Helfgott.smallMoebiusSum_book
    rsFiniteRH x hx

