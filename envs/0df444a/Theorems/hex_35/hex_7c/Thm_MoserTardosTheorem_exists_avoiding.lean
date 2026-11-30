-- Prove2me | Theorems.hex_35.hex_7c.Thm_MoserTardosTheorem_exists_avoiding
-- name    : MoserTardosTheorem.exists_avoiding
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:54:23.489445+00:00
-- url     : https://prove2.me/theorems/357c504a-ce86-4f9e-9d74-43921f5c4656
-- title:
--   Moser Tardos Theorem: exists avoiding
-- statement:
--   **The Lovász Local Lemma** in the variable setting: under its condition some assignment
--   avoids all the events.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/Solution.lean#L211-L215
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/Solution.lean#L211-L215

module
public import Definitions.hex_62.hex_12.Def_MoserTardos_Main
public import Definitions.hex_fa.hex_29.Def_MoserTardosTheorem_Solution
public import Theorems.hex_b3.hex_30.Thm_MoserTardos_Inst_exists_avoiding

set_option autoImplicit true
@[expose] public section
public section
open MoserTardosTheorem
open Finset
variable {ι α : Type*} {n : ℕ}
variable [Fintype ι] [DecidableEq ι] [Fintype α]

theorem MoserTardosTheorem.exists_avoiding (vbl : Fin n → Finset ι) (ev : Fin n → (ι → α) → Prop)
    (hdep : ∀ j (ω ω' : ι → α), (∀ i ∈ vbl j, ω i = ω' i) → (ev j ω ↔ ev j ω'))
    {P : ι → α → ℝ} (hP : IsPMF P) (a₀ : α) {x : Fin n → ℝ} (hx0 : ∀ j, 0 ≤ x j)
    (hx1 : ∀ j, x j < 1) (hlll : ∀ j, pProb P (ev j) ≤ x j * ∏ k ∈ nbr vbl j, (1 - x k)) :
    ∃ ω : ι → α, ∀ j, ¬ ev j ω := by sorry
