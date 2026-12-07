-- Prove2me | Theorems.hex_39.hex_a0.Thm_PvsNP_ProjectedReplayWords_opaque_outputs_are_exactly_recipe_classes
-- name    : PvsNP.ProjectedReplayWords.opaque_outputs_are_exactly_recipe_classes
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-06T11:28:15.536305+00:00
-- url     : https://prove2.me/theorems/39a0b6a8-6678-51fd-ae3e-346e0b07cbef
-- title:
--   Opaque group-action readouts realize exactly the assignments constant on recipe classes
-- statement:
--   Fix group elements indexed by a family of recipes, a type of readout values with a default value, and a predicate on indexed readouts. Consider every permutation action of the group on a state type, every shared seed, and every shared observer. Prove that the predicate holds for all such readouts exactly when it holds for every assignment that is constant on classes of equal recipes.
-- source:
--   Sequential relational verification of compute-copy-uncompute and replay, with free group words for projected effects.

import Mathlib

set_option autoImplicit false

universe u

theorem PvsNP.ProjectedReplayWords.opaque_outputs_are_exactly_recipe_classes {I Out : Type} {G : Type u} [Group G]
    (recipe : I → G) (fallback : Out) (terminal : (I → Out) → Prop) :
    (∀ (Work : Type u) (action : G →* Equiv.Perm Work) (seed : Work) (observe : Work → Out),
      terminal (fun i => observe (action (recipe i) seed))) ↔
    (∀ values : I → Out, (∀ i j, recipe i = recipe j → values i = values j) → terminal values) := by
  sorry
