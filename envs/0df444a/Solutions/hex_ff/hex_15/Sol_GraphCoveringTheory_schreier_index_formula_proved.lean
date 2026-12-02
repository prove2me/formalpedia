-- Prove2me | solution 1 for GraphCoveringTheory.schreier_index_formula_proved
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T14:09:41.009703+00:00
-- url     : https://prove2.me/submissions/6cdc893c-7fa3-4340-b788-9c6f469dec9b

import Definitions.hex_d3.hex_fd.Def_GraphCoveringTheory_SchreierCover
import Mathlib.CategoryTheory.Groupoid.FreeGroupoid
import Mathlib.Tactic
import Definitions.hex_db.hex_51.Def_GraphCoveringTheory_IndexFormula
import Theorems.hex_a8.hex_5d.Thm_GraphCoveringTheory_schreier_index_formula_fintype_proved

set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.ActionCategory CategoryTheory.SingleObj Quiver FreeGroup
noncomputable section
universe u
open GraphCoveringTheory
namespace GraphCoveringTheory
theorem _root_.solution (n : ℕ)
    (H : Subgroup (FreeGroup (Fin n))) [H.FiniteIndex] (hn : 0 < n) :
    Nonempty (H ≃* FreeGroup (Fin (1 + H.index * (n - 1)))) := by
  letI : Fintype (Fin n) := Fin.fintype n
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h := schreier_index_formula_fintype_proved (Fin n) H
  rw [Fintype.card_fin] at h
  exact h
end GraphCoveringTheory
