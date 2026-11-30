-- Prove2me | solution 1 for GraphBlocks.isNonseparable_pair
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:57:52.410977+00:00
-- url     : https://prove2.me/submissions/602d5e6d-a474-4f9d-83e7-b044a96f1a2a

module
public import Mathlib
public import Definitions.hex_1c.hex_4d.Def_ChoosabilityLib_ErdosRubinTaylor
public import Definitions.hex_64.hex_32.Def_ChoosabilityLib_Blocks
public import Theorems.hex_df.hex_4e.Thm_GraphBlocks_sconn_pair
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
theorem _root_.solution {a b : V} (h : G.Adj a b) : IsNonseparable G {a, b} := by
  rw [isNonseparable_iff]
  refine ⟨sconn_pair h, fun x _ h3 => ?_⟩
  have := Set.ncard_insert_le a {b}
  rw [Set.ncard_singleton] at this
  omega
end GraphBlocks
