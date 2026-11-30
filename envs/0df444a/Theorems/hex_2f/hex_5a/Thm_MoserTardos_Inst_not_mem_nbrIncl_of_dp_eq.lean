-- Prove2me | Theorems.hex_2f.hex_5a.Thm_MoserTardos_Inst_not_mem_nbrIncl_of_dp_eq
-- name    : MoserTardos.Inst.not_mem_nbrIncl_of_dp_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:40:48.870089+00:00
-- url     : https://prove2.me/theorems/2f5a17fd-9b54-485a-b510-739ef63b571e
-- title:
--   Inst: not mem nbr Incl of dp eq
-- statement:
--   Two distinct steps of the tree at the same depth carry neither equal nor neighbouring
--   events.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/LogTree.lean#L230-L239
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/LogTree.lean#L230-L239

module
public import Definitions.hex_4d.hex_73.Def_MoserTardos_WitnessTree
public import Definitions.hex_c6.hex_57.Def_MoserTardos_LogTree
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

theorem MoserTardos.Inst.not_mem_nbrIncl_of_dp_eq (hs : I.logAt T s = some j₀) {r u : ℕ} (hr : I.Mem T s r)
    (hu : I.Mem T s u) (hne : r ≠ u) (hd : I.dp T s r = I.dp T s u) :
    I.lab T j₀ r ∉ I.nbrIncl (I.lab T j₀ u) := by sorry
