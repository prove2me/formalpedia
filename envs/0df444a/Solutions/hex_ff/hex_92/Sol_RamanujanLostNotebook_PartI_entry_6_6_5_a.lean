-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_6_6_5_a
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T17:16:40.180708+00:00
-- url     : https://prove2.me/submissions/433a292d-1b92-44ef-a5f0-26abb87fe47c

import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_6_6_5_a`

Title: Five-place approximation to 1/√3.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Entry 6.6.5, p. 169, first unnumbered display.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution  :
    |(1 / Real.sqrt 3 : ℝ) - (57735 / 100000 : ℝ)| < (1 / 200000 : ℝ) := by
  have hs : 0 < Real.sqrt (3 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hsq : (Real.sqrt (3 : ℝ)) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hx : 0 < (1 / Real.sqrt 3 : ℝ) := by positivity
  have hx2 : (1 / Real.sqrt 3 : ℝ) ^ 2 = 1 / 3 := by
    rw [div_pow, hsq]
    norm_num
  apply abs_lt.mpr
  constructor
  · by_contra! h
    have hh := mul_nonneg
      (show 0 ≤ (57735 / 100000 - 1 / 200000 : ℝ) -
        1 / Real.sqrt 3 by linarith)
      (show 0 ≤ (57735 / 100000 - 1 / 200000 : ℝ) +
        1 / Real.sqrt 3 by linarith)
    nlinarith only [hh, hx2]
  · by_contra! h
    have hh := mul_nonneg
      (show 0 ≤ (1 / Real.sqrt 3 : ℝ) -
        (57735 / 100000 + 1 / 200000) by linarith)
      (show 0 ≤ (1 / Real.sqrt 3 : ℝ) +
        (57735 / 100000 + 1 / 200000) by linarith)
    nlinarith only [hh, hx2]
