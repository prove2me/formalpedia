-- Prove2me | solution 1 for CernyMarkovCore.cerny_potential_case3_poisson
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:36:55.256676+00:00
-- url     : https://prove2.me/submissions/124ea0ab-664f-49a8-b056-c6cf1421a123

import Definitions.hex_60.hex_d5.Def_CernyMarkovCore_93YRKE
import Theorems.hex_db.hex_5b.Thm_CernyMarkovCore_cerny_potential_case2_poisson

open CernyMarkovCore

theorem solution (gl p q : Int) :
    let Q := p + q
    let deltaA := (-binom3x6 (gl + 1)) * Q * Q + cernyWrapPsi6 0 (gl - 1) p Q
    let deltaB := (-binom3x6 (gl + 1)) * Q * Q + cernyWrapPsi6 0 gl p Q
    p * deltaA + q * deltaB = 6 * p * p * q := by
  have h := cerny_potential_case2_poisson 1 gl p q
  have b1 : binom3x6 1 = 0 := rfl
  have b2 : binom3x6 (1 + 1) = 0 := rfl
  have p0 : cernyWrapPsi6 (1 - 1) 0 p (p + q) = 0 := by
    dsimp only [cernyWrapPsi6, binom3x6, binom2x2]; simp
  simpa only [b1, b2, p0, Int.zero_sub, Int.sub_zero] using h
