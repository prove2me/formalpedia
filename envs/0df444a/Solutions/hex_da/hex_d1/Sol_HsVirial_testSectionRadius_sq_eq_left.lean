-- Prove2me | solution 1 for HsVirial.testSectionRadius_sq_eq_left
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:46:29.410124+00:00
-- url     : https://prove2.me/submissions/9433ac79-13be-4121-9d5e-d48a74d798c2

import Definitions.hex_f0.hex_0d.Def_HardSphereCompound
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Theorems.hex_f2.hex_fb.Thm_HsVirial_testSectionRadius_sq

set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution (s t : ℝ)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hmid : s / 2 < t) (htop : t ≤ 1) :
    testSectionRadius s t ^ 2 = 1 - t ^ 2 := by
  have htlow : -1 ≤ t := by linarith
  have htslow : -1 ≤ t - s := by linarith
  have htshigh : t - s ≤ 1 := by linarith
  have hA : 0 ≤ 1 - t ^ 2 := by
    have hprod : 0 ≤ (t + 1) * (1 - t) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hB : 0 ≤ 1 - (t - s) ^ 2 := by
    have hprod : 0 ≤ (t - s + 1) * (1 - (t - s)) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hAB : 1 - t ^ 2 ≤ 1 - (t - s) ^ 2 := by
    have hprod : s * (s - 2 * t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hs0 (by linarith)
    nlinarith
  rw [testSectionRadius_sq, max_eq_right hA, max_eq_right hB,
    min_eq_left hAB]
end HsVirial
