-- Prove2me | solution 2 for ActuarialValuation.cm1JointLifeAnnuity_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:24:25.973345+00:00
-- url     : https://prove2.me/submissions/ab1aa338-929c-4f29-9cb3-a4a216db3c4f

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Definitions.hex_d8.hex_bb.Def_actuarial_cm1JointLifeAnnuity
open ActuarialValuation
theorem solution (discount both : ℕ → ℝ) : cm1JointLifeAnnuity discount both 0 = 0 := by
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
  | (try unfold cm1JointLifeAnnuity; try unfold discount; try unfold both; first | rfl | simp_all | ring | omega | grind | aesop)
