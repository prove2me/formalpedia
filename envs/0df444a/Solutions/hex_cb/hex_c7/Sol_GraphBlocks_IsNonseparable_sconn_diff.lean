-- Prove2me | solution 1 for GraphBlocks.IsNonseparable.sconn_diff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:38:25.341453+00:00
-- url     : https://prove2.me/submissions/86a0ced5-e0ee-4d62-bb36-9a00eb0b84b9

module
public import Mathlib
public import Definitions.hex_1c.hex_4d.Def_ChoosabilityLib_ErdosRubinTaylor
public import Definitions.hex_64.hex_32.Def_ChoosabilityLib_Blocks
public import Theorems.hex_30.hex_d8.Thm_GraphBlocks_sconn_singleton
public import Theorems.hex_92.hex_ac.Thm_GraphBlocks_isNonseparable_iff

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
theorem _root_.solution [Finite V] {S : Set V} (hS : IsNonseparable G S) (x : V)
    (hne : (S \ {x}).Nonempty) : SConn G (S \ {x}) := by
  rw [isNonseparable_iff] at hS
  by_cases hx : x ∈ S
  · by_cases h3 : 3 ≤ S.ncard
    · exact hS.2 x hx h3
    · obtain ⟨a, ha⟩ := hne
      have h1 : (S \ {x}).ncard ≤ 1 := by
        rw [Set.ncard_sdiff_singleton_of_mem hx]; omega
      rcases (Set.ncard_le_one_iff_eq (Set.toFinite _)).1 h1 with h | ⟨b, hb⟩
      · rw [h] at ha; exact absurd ha (Set.notMem_empty a)
      · rw [hb]; exact sconn_singleton b
  · rw [Set.sdiff_singleton_eq_self hx]; exact hS.1
end IsNonseparable
end GraphBlocks
