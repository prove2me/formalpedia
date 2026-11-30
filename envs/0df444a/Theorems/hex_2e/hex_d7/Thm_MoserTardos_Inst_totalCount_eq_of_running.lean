-- Prove2me | Theorems.hex_2e.hex_d7.Thm_MoserTardos_Inst_totalCount_eq_of_running
-- name    : MoserTardos.Inst.totalCount_eq_of_running
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T05:01:42.517461+00:00
-- url     : https://prove2.me/theorems/2ed711cc-3fac-495f-86fc-324dc8f75eb6
-- title:
--   Inst: total Count eq of running
-- statement:
--   If the algorithm is still running after `t` steps, all of them were resamplings.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/Main.lean#L126-L130
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/Main.lean#L126-L130

module
public import Definitions.hex_c6.hex_57.Def_MoserTardos_LogTree
public import Definitions.hex_62.hex_12.Def_MoserTardos_Main
set_option autoImplicit true
@[expose] public section
public section
open MoserTardos
open Finset Pseudorandom
open MoserTardos.Inst
variable {ι α : Type*} [DecidableEq ι] {n : ℕ} (I : Inst ι α n)
variable [Fintype ι] [Fintype α] {P : ι → α → ℝ} {x : Fin n → ℝ}

theorem MoserTardos.Inst.totalCount_eq_of_running {T : ι → ℕ → α} {t : ℕ} (h : ∀ s < t, (I.logAt T s).isSome) :
    I.totalCount T t = t := by sorry
