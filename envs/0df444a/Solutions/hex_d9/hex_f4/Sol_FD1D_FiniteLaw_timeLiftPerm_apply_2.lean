-- Prove2me | solution 2 for FD1D.FiniteLaw.timeLiftPerm_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:09.644767+00:00
-- url     : https://prove2.me/submissions/41ab8404-65f9-46f2-9b4f-9f5c2eec90c7

import Mathlib
import Definitions.hex_4d.hex_ae.Def_FD1D_Expectations
import Definitions.hex_9a.hex_6c.Def_FD1D_Averaging
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.FiniteLaw
variable {α : Type*} [Fintype α]
theorem solution {T : ℕ} (e : Equiv.Perm α)
    (t : Fin T) (x : α) :
    timeLiftPerm e (t, x) = (t, e x) := by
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
  | (try unfold timeLiftPerm; first | rfl | simp_all | ring | omega | grind | aesop)
