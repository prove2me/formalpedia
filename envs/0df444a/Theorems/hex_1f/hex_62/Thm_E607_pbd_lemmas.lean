-- Prove2me | Theorems.hex_1f.hex_62.Thm_E607_pbd_lemmas
-- name    : E607.pbd_lemmas
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:24:20.430075+00:00
-- url     : https://prove2.me/theorems/1f62a359-2ad7-5071-8db0-e0d3fb56d0ab
-- title:
--   E607: pbd lemmas
-- statement:
--   (a) Every block of P has size ≥ 2.
--       (b) PBD-pair property: for distinct x, y ∈ P there is a unique block
--           containing both. Uniqueness follows from the line_eq lemma.
--
--   Source: https://github.com/raphaeldelors-code/palomar-erdos607/blob/45ef2462f0a9f139734ac590238456229bca068b/Solution.lean#L166-L266
-- source:
--   https://github.com/raphaeldelors-code/palomar-erdos607/blob/45ef2462f0a9f139734ac590238456229bca068b/Solution.lean#L166-L266

module
public import Mathlib
public import Definitions.hex_ea.hex_de.Def_Erdos607_Solution
set_option autoImplicit true
@[expose] public section
open Set Finset
attribute [instance] Classical.propDecidable
open E607

theorem E607.pbd_lemmas (P : Finset (ℝ × ℝ)) :
    (∀ B ∈ blocks P, 2 ≤ B.card) ∧
    (∀ x ∈ P, ∀ y ∈ P, x ≠ y → (∃! B, B ∈ blocks P ∧ x ∈ B ∧ y ∈ B)) := by sorry
