-- Prove2me | solution 2 for Sabidussi.tripleDifference_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:24:03.524875+00:00
-- url     : https://prove2.me/submissions/9460ef0d-5079-4e47-a1ff-f081d390f795

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import Definitions.hex_5a.hex_56.Def_Sabidussi_Color
set_option autoImplicit true
open Sabidussi
open scoped BigOperators
theorem solution (t : Color) :
    tripleDifference t 1 = (t.2, t.1 + t.2) := by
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
  | (try unfold tripleDifference; first | rfl | simp_all | ring | omega | grind | aesop)
