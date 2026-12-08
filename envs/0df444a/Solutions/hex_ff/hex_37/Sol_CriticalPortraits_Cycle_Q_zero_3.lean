-- Prove2me | solution 3 for CriticalPortraits.Cycle.Q_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:38:21.483064+00:00
-- url     : https://prove2.me/submissions/168ddc43-38b5-461f-99e5-9c355453540d

module
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.OfScientific
public import Mathlib.Tactic.Ring.RingNF
public import Definitions.hex_fd.hex_c7.Def_LeanPool_CriticalPortraits_CycleLemma
set_option autoImplicit true
@[expose] public section
public section
open CriticalPortraits CriticalPortraits.Cycle
variable {n : ℕ}
theorem solution (a : ℕ → ℤ) : Q a 0 = 0 := by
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
