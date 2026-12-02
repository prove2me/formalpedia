-- Prove2me | solution 1 for GraphCoveringTheory.freeGroupoid_end_free_rank
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T14:09:01.152248+00:00
-- url     : https://prove2.me/submissions/bc4be783-5dd0-43ed-876e-07fe72d283ac

import Definitions.hex_d3.hex_fd.Def_GraphCoveringTheory_SchreierCover
import Mathlib.CategoryTheory.Groupoid.FreeGroupoid
import Mathlib.Tactic
import Definitions.hex_db.hex_51.Def_GraphCoveringTheory_IndexFormula
import Theorems.hex_2d.hex_92.Thm_GraphCoveringTheory_freeGroupoid_end_free_basis

set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.ActionCategory CategoryTheory.SingleObj Quiver FreeGroup
noncomputable section
universe u
open GraphCoveringTheory
namespace GraphCoveringTheory
theorem _root_.solution (G : Type u) [Groupoid G]
    [IsFreeGroupoid G] [IsConnected G]
    [Fintype (IsFreeGroupoid.Generators G)]
    [∀ a b : IsFreeGroupoid.Generators G, Fintype (a ⟶ b)] (r : G) :
    Nonempty (End r ≃* FreeGroup (Fin
      (Fintype.card (Quiver.Total (IsFreeGroupoid.Generators G)) + 1 -
        Fintype.card (IsFreeGroupoid.Generators G)))) := by
  rcases freeGroupoid_end_free_basis G r with ⟨B⟩
  exact ⟨B.repr⟩
end GraphCoveringTheory
