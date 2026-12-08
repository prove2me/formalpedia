-- Prove2me | solution 3 for SZ.mem_S_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:49:58.089504+00:00
-- url     : https://prove2.me/submissions/ba20090d-7086-46a7-a65b-e658718e3ca2

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Definitions.hex_87.hex_e1.Def_SZ_Defs
set_option autoImplicit false
open SZ
open Int
theorem solution {α : ℝ} : α ∈ S ↔ 1 < α ∧ α ∉ MahlerZ := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold MahlerZ; first | tauto | simp_all | grind | aesop)
