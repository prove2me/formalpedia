-- Prove2me | solution 1 for GraphBlocks.IsNonseparable.union
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:58:09.565438+00:00
-- url     : https://prove2.me/submissions/c7a66fd6-c210-4422-96c7-a572edbbf440

module
public import Mathlib
public import Definitions.hex_1c.hex_4d.Def_ChoosabilityLib_ErdosRubinTaylor
public import Definitions.hex_64.hex_32.Def_ChoosabilityLib_Blocks
public import Theorems.hex_db.hex_30.Thm_GraphBlocks_sconn_union
public import Theorems.hex_92.hex_ac.Thm_GraphBlocks_isNonseparable_iff
public import Theorems.hex_9f.hex_f8.Thm_GraphBlocks_IsNonseparable_sconn
public import Theorems.hex_cb.hex_c7.Thm_GraphBlocks_IsNonseparable_sconn_diff

set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open GraphBlocks
variable {V : Type*} (G : SimpleGraph V)
open ErdosRubinTaylor
variable {G}
namespace GraphBlocks
namespace IsNonseparable
theorem _root_.solution [Finite V] {S T : Set V} (hS : IsNonseparable G S)
    (hT : IsNonseparable G T) (h2 : 2 ≤ (S ∩ T).ncard) : IsNonseparable G (S ∪ T) := by
  have hST : ∀ x, ((S ∩ T) \ {x}).Nonempty := fun x => by
    apply Set.nonempty_of_ncard_ne_zero
    have := Set.le_ncard_sdiff {x} (S ∩ T)
    rw [Set.ncard_singleton] at this
    omega
  rw [isNonseparable_iff]
  refine ⟨sconn_union hS.sconn hT.sconn ?_, fun x _ _ => ?_⟩
  · exact Set.nonempty_of_ncard_ne_zero (by omega)
  · obtain ⟨z, ⟨hzS, hzT⟩, hzx⟩ := hST x
    rw [Set.union_sdiff_distrib]
    exact sconn_union (hS.sconn_diff x ⟨z, hzS, hzx⟩) (hT.sconn_diff x ⟨z, hzT, hzx⟩)
      ⟨z, ⟨hzS, hzx⟩, hzT, hzx⟩
end IsNonseparable
end GraphBlocks
