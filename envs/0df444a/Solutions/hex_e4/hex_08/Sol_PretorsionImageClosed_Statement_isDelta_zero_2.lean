-- Prove2me | solution 2 for PretorsionImageClosed.Statement.isDelta_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:59.236742+00:00
-- url     : https://prove2.me/submissions/cf0cc18f-6798-400e-b7e2-9bde0fa5b2bc

module
public import Definitions.hex_7a.hex_fd.Def_PretorsionImageClosed_Statement
public import Mathlib.Tactic.LinearCombination
public import Definitions.hex_87.hex_e0.Def_PretorsionImageClosed_Gandhi_Delta
set_option autoImplicit true
@[expose] public section
public section
set_option autoImplicit false
noncomputable section
open PretorsionImageClosed PretorsionImageClosed.Statement
open Polynomial
theorem solution : IsDelta (0 : Rq[X]) 0 := by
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
