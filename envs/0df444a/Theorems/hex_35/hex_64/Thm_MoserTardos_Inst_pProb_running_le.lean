-- Prove2me | Theorems.hex_35.hex_64.Thm_MoserTardos_Inst_pProb_running_le
-- name    : MoserTardos.Inst.pProb_running_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T05:01:38.597251+00:00
-- url     : https://prove2.me/theorems/3564997e-ed1b-432a-979a-f5e1050ac038
-- title:
--   Inst: p Prob running le
-- statement:
--   The probability that the algorithm is still running after `t` steps is at most
--   `(∑ j, x j / (1 - x j)) / t`.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/Main.lean#L134-L147
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/Main.lean#L134-L147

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

theorem MoserTardos.Inst.pProb_running_le (hP : IsPMF P) (a₀ : α) (hx0 : ∀ j, 0 ≤ x j)
    (hx1 : ∀ j, x j < 1) (hlll : ∀ j, pProb P (I.ev j) ≤ x j * ∏ k ∈ I.nbr j, (1 - x k))
    {t : ℕ} (ht : 0 < t) :
    pProb (tableLaw P t) (fun T => ∀ s < t, (I.logAt (extend a₀ T) s).isSome) ≤
      (∑ j, x j / (1 - x j)) / t := by sorry
