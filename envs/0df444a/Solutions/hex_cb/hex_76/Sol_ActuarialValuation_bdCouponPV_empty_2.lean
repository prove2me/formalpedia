-- Prove2me | solution 2 for ActuarialValuation.bdCouponPV_empty
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:23:36.41402+00:00
-- url     : https://prove2.me/submissions/f40cf41a-e483-48cd-8c02-f226d554d3a9

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Definitions.hex_37.hex_5c.Def_actuarial_bdCouponPV
open ActuarialValuation
theorem solution (D c : ℕ → ℝ) : bdCouponPV D c 0 = 0 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold bdCouponPV; first | rfl | simp_all | ring | omega | grind | aesop)
