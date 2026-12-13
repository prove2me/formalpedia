-- Prove2me | solution 2 for ActuarialValuation.frImmediateValue_empty
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:24:56.575958+00:00
-- url     : https://prove2.me/submissions/b44ac44e-dd76-4d56-8160-09247d5dd7f6

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Definitions.hex_64.hex_2c.Def_actuarial_frImmediateValue
open ActuarialValuation
theorem solution (c : ℕ → ℝ) (discount : ℝ → ℝ) (p q : ℕ → ℝ) (m : ℕ) : frImmediateValue c discount p q 0 m = 0 := by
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
  | (try unfold frImmediateValue; try unfold discount; first | rfl | simp_all | ring | omega | grind | aesop)
