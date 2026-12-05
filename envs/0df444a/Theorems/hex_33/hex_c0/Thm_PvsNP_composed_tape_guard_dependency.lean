-- Prove2me | Theorems.hex_33.hex_c0.Thm_PvsNP_composed_tape_guard_dependency
-- name    : PvsNP.composed_tape_guard_dependency
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T02:32:37.495873+00:00
-- url     : https://prove2.me/theorems/33c0f6f9-43d3-59cb-9687-8620398362fc
-- title:
--   Only unwritten downstream cells remain dependencies of a composed tape guard
-- statement:
--   Two guards depend on specified cells of a store. Apply a fixed partial overwrite between them. The conjunction of the first guard and the second guard after the overwrite depends on the first guard cells and the second guard cells that the overwrite leaves unchanged.
-- source:
--   Weakest-precondition composition for partial constant overwrites and explicit tape-read guards.

import Mathlib

theorem PvsNP.composed_tape_guard_dependency {Cell Symbol : Type} (G H : (Cell → Symbol) → Prop)
    (patch : Cell → Option Symbol) (left right : Set Cell)
    (g_dep : ∀ ⦃s t : Cell → Symbol⦄, Set.EqOn s t left → (G s ↔ G t))
    (h_dep : ∀ ⦃s t : Cell → Symbol⦄, Set.EqOn s t right → (H s ↔ H t))
    (s t : Cell → Symbol)
    (agree : Set.EqOn s t (left ∪ {i | i ∈ right ∧ patch i = none})) :
    (G s ∧ H (fun i => (patch i).getD (s i))) ↔
      (G t ∧ H (fun i => (patch i).getD (t i))) := by sorry
