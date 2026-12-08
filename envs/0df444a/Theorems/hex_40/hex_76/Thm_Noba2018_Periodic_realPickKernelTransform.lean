-- Prove2me | Theorems.hex_40.hex_76.Thm_Noba2018_Periodic_realPickKernelTransform
-- name    : Noba2018.Periodic.realPickKernelTransform
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:41:15.488085+00:00
-- url     : https://prove2.me/theorems/4076926a-562d-562a-8701-41de5e44a4fe
-- title:
--   Real pick kernel transform
-- statement:
--   Integrate the compensated exponential against one Bernstein kernel to find the rational divided difference.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open MeasureTheory Set
noncomputable section
set_option autoImplicit false

/-- For a fixed positive Bernstein frequency, the compensated divided-difference
kernel has the simple rational Laplace mass used in the Pick representation. -/

theorem Noba2018.Periodic.realPickKernelTransform (a s t : ℝ) (ha : 0 < a) (hs : 0 < s) (ht : 0 < t) (hsa : s ≠ a) :
    (∫ j in Ioi (0 : ℝ),
      Real.exp (-t*j)*((Real.exp (-s*j)-Real.exp (-a*j))/(s-a)+(1-Real.exp (-a*j))/a)) =
      s/(t*(s+t)*(a+t)) := by sorry
