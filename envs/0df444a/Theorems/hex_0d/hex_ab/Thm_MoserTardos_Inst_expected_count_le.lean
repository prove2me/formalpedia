-- Prove2me | Theorems.hex_0d.hex_ab.Thm_MoserTardos_Inst_expected_count_le
-- name    : MoserTardos.Inst.expected_count_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:59:41.614525+00:00
-- url     : https://prove2.me/theorems/0dab0db6-6d05-4ade-a328-365e0858eb17
-- title:
--   Inst: expected count le
-- statement:
--   **The Moser–Tardos theorem.** Under the condition of the Lovász Local Lemma, the expected
--   number of resamplings of the event `j` among the first `t` steps of the algorithm, run on a random
--   table of depth `t`, is at most `x j / (1 - x j)`.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/Main.lean#L63-L80
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/Main.lean#L63-L80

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
open Classical

theorem MoserTardos.Inst.expected_count_le (hP : IsPMF P) (a₀ : α) (hx0 : ∀ j, 0 ≤ x j) (hx1 : ∀ j, x j < 1)
    (hlll : ∀ j, pProb P (I.ev j) ≤ x j * ∏ k ∈ I.nbr j, (1 - x k)) (j : Fin n) (t : ℕ) :
    pE (tableLaw P t) (fun T => (I.count (extend a₀ T) j t : ℝ)) ≤ x j / (1 - x j) := by sorry
