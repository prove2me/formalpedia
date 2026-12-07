-- Prove2me | solution 2 for MoserTardos.Inst.sum_weight_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:30:14.512585+00:00
-- url     : https://prove2.me/submissions/18b36637-de12-4195-92ab-32f067115f6e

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
  first | rfl | exact map_zero _ | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | ring | omega
