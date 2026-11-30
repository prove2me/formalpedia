-- Prove2me | Theorems.hex_48.hex_20.Thm_MoserTardos_Inst_adj_of_mem_nbrIncl
-- name    : MoserTardos.Inst.adj_of_mem_nbrIncl
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:40:09.228496+00:00
-- url     : https://prove2.me/theorems/4820924e-0207-5a25-b219-91597e8d10f8
-- title:
--   Inst: adj of mem nbr Incl
-- statement:
--   The Inst construction uses the adj of mem nbr Incl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/LogTree.lean#L223-L226
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/LogTree.lean#L223-L226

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

theorem MoserTardos.Inst.adj_of_mem_nbrIncl (hs : I.logAt T s = some j₀) {r u : ℕ} (hr : I.Mem T s r)
    (hu : I.Mem T s u) (h : I.lab T j₀ r ∈ I.nbrIncl (I.lab T j₀ u)) :
    I.Adj (I.logAt T r) (I.logAt T u) := by sorry
