-- Prove2me | solution 2 for Sabidussi.bracketRightHom_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:07.447482+00:00
-- url     : https://prove2.me/submissions/00fa8e8f-c8ad-48b1-9565-29c816e73ce6

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import Definitions.hex_5a.hex_56.Def_Sabidussi_Color
set_option autoImplicit true
open Sabidussi
open scoped BigOperators
theorem solution (x y : Color) : bracketRightHom x y = bracket x y := by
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
  | (try unfold bracketRightHom; try unfold bracket; first | rfl | simp_all | ring | omega | grind | aesop)
