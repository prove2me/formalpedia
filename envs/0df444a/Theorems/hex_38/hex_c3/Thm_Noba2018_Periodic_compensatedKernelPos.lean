-- Prove2me | Theorems.hex_38.hex_c3.Thm_Noba2018_Periodic_compensatedKernelPos
-- name    : Noba2018.Periodic.compensatedKernelPos
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:11:17.900206+00:00
-- url     : https://prove2.me/theorems/38c3cb4b-f5b3-5074-87f3-923daa3a64e9
-- title:
--   Compensated kernel pos
-- statement:
--   Show the first-order-compensated exponential difference is nonnegative.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic
import Theorems.hex_7a.hex_33.Thm_Noba2018_Periodic_expDividedDifference

open Noba2018.Periodic

open MeasureTheory Set
open scoped Interval
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.compensatedKernelPos (a s j : ℝ) (ha : 0 < a) (hs : 0 < s) (hsa : s ≠ a) (hj : 0 ≤ j) :
    0 ≤ (Real.exp (-s*j)-Real.exp (-a*j))/(s-a)+(1-Real.exp (-a*j))/a := by sorry
