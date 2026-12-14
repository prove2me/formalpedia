-- Prove2me | solution 2 for ActuarialValuation.ruStopped_at_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:19:29.38282+00:00
-- url     : https://prove2.me/submissions/50f1b2d2-6bf7-41ed-b255-a47ea1e63a0a

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Definitions.hex_b5.hex_ed.Def_actuarial_ruStopped
open ActuarialValuation
theorem solution {m : ℕ} (p : Fin m → ℝ) (X : ℕ → Fin m → ℝ) (τ : Fin m → ℕ) (ω : Fin m) : ruStopped X τ 0 ω = X 0 ω := by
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
  | (try unfold ruStopped; first | rfl | simp_all | ring | omega | grind | aesop)
