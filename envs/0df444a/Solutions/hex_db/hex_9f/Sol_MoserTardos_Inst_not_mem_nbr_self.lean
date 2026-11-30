-- Prove2me | solution 1 for MoserTardos.Inst.not_mem_nbr_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:37:02.712996+00:00
-- url     : https://prove2.me/submissions/1f09d48b-bd0e-4c85-822f-c8e6caa3c2f1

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
theorem _root_.solution (j : Fin n) : j ∉ I.nbr j := by
  simp [nbr]
end MoserTardos.Inst
