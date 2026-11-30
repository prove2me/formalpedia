-- Prove2me | Theorems.hex_17.hex_67.Thm_MoserTardos_Inst_pProb_check_le
-- name    : MoserTardos.Inst.pProb_check_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:40:32.967486+00:00
-- url     : https://prove2.me/theorems/1767c724-40af-50c9-90fa-fd3913d55e19
-- title:
--   Inst: p Prob check le
-- statement:
--   **The `τ`-check is unlikely.** The probability that a tree passes the check on a random
--   table is at most its weight.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/WitnessTree.lean#L120-L176
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/WitnessTree.lean#L120-L176

module
public import Definitions.hex_aa.hex_d4.Def_MoserTardos_GaltonWatson
public import Definitions.hex_0e.hex_7a.Def_MoserTardos_Indep
public import Definitions.hex_4d.hex_73.Def_MoserTardos_WitnessTree
set_option autoImplicit true
@[expose] public section
public section
open MoserTardos
open Finset Pseudorandom
open MoserTardos.Inst
variable {ι α : Type*} [DecidableEq ι] {n : ℕ} (I : Inst ι α n)

theorem MoserTardos.Inst.pProb_check_le [Fintype ι] [Fintype α] {P : ι → α → ℝ} (hP : IsPMF P) (a₀ : α) (L : ℕ)
    {d : ℕ} {j : Fin n} (τ : I.Tr d j) :
    pProb (tableLaw P L) (I.Check a₀ τ) ≤ I.weight (fun k => pProb P (I.ev k)) d j τ := by sorry
