-- Prove2me | solution 1 for MoserTardos.Inst.sum_weight_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:48:52.27879+00:00
-- url     : https://prove2.me/submissions/7e8aec52-6c72-45c6-86dd-7ebc389d53f7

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
namespace MoserTardos.Inst
theorem _root_.solution (p : Fin n → ℝ) (j : Fin n) : ∑ τ : I.Tr 0 j, I.weight p 0 j τ = 0 := by
  show ∑ τ : PEmpty, _ = 0
  exact Finset.sum_of_isEmpty _
end MoserTardos.Inst
