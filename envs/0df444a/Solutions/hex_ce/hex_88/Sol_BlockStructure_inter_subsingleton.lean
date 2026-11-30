-- Prove2me | solution 1 for BlockStructure.inter_subsingleton
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:33:16.45075+00:00
-- url     : https://prove2.me/submissions/b3a40160-6c99-4d76-8d41-ee3fe12dcf99

module
public import Mathlib
public import Definitions.hex_3a.hex_ad.Def_BrooksLib_Brooks
public import Definitions.hex_64.hex_32.Def_ChoosabilityLib_Blocks
public import Definitions.hex_ba.hex_5b.Def_Brooks_Solution
public import Theorems.hex_bf.hex_cc.Thm_GraphBlocks_inter_subsingleton


set_option autoImplicit true
@[expose] public section
public section
open SimpleGraph
open BlockStructure
open GraphBlocks
variable {V : Type*} (G : SimpleGraph V)
namespace BlockStructure
theorem _root_.solution [Finite V] {B B' : Set V} (hB : IsBlock G B) (hB' : IsBlock G B')
    (hne : B ≠ B') : (B ∩ B').Subsingleton :=
  GraphBlocks.inter_subsingleton G hB hB' hne
end BlockStructure
