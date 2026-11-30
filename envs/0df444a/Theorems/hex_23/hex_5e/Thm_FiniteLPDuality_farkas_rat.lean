-- Prove2me | Theorems.hex_23.hex_5e.Thm_FiniteLPDuality_farkas_rat
-- name    : FiniteLPDuality.farkas_rat
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:00:43.951184+00:00
-- url     : https://prove2.me/theorems/235ebd39-a9d5-410d-b590-dc5b4dd67dd0
-- title:
--   Finite LPDuality: farkas rat
-- statement:
--   The Finite LPDuality construction uses the farkas rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/Solution.lean#L199-L202
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/Solution.lean#L199-L202

module
public import Mathlib
public import Definitions.hex_07.hex_c4.Def_ErdosPaperI_Sharp
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Definitions.hex_ff.hex_5d.Def_ErdosPaperI_StrongDuality
public import Definitions.hex_f4.hex_c6.Def_ErdosPaperI_Solution
set_option autoImplicit true
@[expose] public section
public section
open FiniteLPDuality

theorem FiniteLPDuality.farkas_rat {J N : Type*} [Fintype J] [Fintype N] (M : J → N → ℚ) (b : J → ℚ) :
    (∃ x : N → ℚ, ∀ j, ∑ k, M j k * x k ≤ b j) ∨
      ∃ y : J → ℚ, (∀ j, 0 ≤ y j) ∧ (∀ k, ∑ j, y j * M j k = 0) ∧ ∑ j, y j * b j < 0 := by sorry
