-- Prove2me | solution 1 for MoserTardos.Inst.le_of_isDesc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:41:15.656937+00:00
-- url     : https://prove2.me/submissions/776d6912-8b73-4b72-a199-c7effba3b676

module
public import Definitions.hex_4d.hex_73.Def_MoserTardos_WitnessTree
public import Definitions.hex_c6.hex_57.Def_MoserTardos_LogTree
public import Theorems.hex_d0.hex_23.Thm_MoserTardos_Inst_par_spec

set_option autoImplicit true
@[expose] public section
public section
open MoserTardos
open Finset Pseudorandom
open MoserTardos.Inst
variable {ι α : Type*} [DecidableEq ι] {n : ℕ} (I : Inst ι α n)
variable (T : ι → ℕ → α) (s : ℕ)
variable {T s}
variable {j₀ : Fin n}
namespace MoserTardos.Inst
theorem _root_.solution {u r : ℕ} (h : I.IsDesc T s u r) : u ≤ r := by
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih => exact ih.trans (I.par_spec hbc).1.le
end MoserTardos.Inst
