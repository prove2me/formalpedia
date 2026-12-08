-- Prove2me | solution 3 for actuarial_c_cont_fractional_due_zero_term
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:23:18.016044+00:00
-- url     : https://prove2.me/submissions/f76c0ebf-00d1-42c6-aafa-5d8a4b6894a4

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_c8.hex_db.Def_actuarial_c_cont_fractionalTime
import Definitions.hex_5c.hex_42.Def_actuarial_c_cont_fractionalDuePV

open ActuarialAssurances.Continuous

open MeasureTheory
theorem solution (m : ℕ) (delta t : ℝ) :
    fractionalDuePV m 0 delta t = 0 := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold fractionalDuePV; try unfold delta; first | rfl | omega | ring | norm_num | simp_all | grind)
