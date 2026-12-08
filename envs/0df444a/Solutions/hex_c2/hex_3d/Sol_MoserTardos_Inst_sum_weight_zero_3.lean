-- Prove2me | solution 3 for MoserTardos.Inst.sum_weight_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:39:23.08529+00:00
-- url     : https://prove2.me/submissions/55bb180e-90c5-4009-a175-ce044095729e

module
public import Definitions.hex_89.hex_2c.Def_MoserTardos_Defs
public import Definitions.hex_aa.hex_d4.Def_MoserTardos_GaltonWatson
set_option autoImplicit true
@[expose] public section
public section
open MoserTardos
open Finset
open MoserTardos.Inst
variable {ι α : Type*} [DecidableEq ι] {n : ℕ} (I : Inst ι α n)
theorem solution (p : Fin n → ℝ) (j : Fin n) : ∑ τ : I.Tr 0 j, I.weight p 0 j τ = 0 := by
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
  | (try unfold I.Tr; try unfold I.weight; first | rfl | simp_all | ring | omega | grind | aesop)
