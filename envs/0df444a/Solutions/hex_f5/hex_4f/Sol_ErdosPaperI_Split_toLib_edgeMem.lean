-- Prove2me | solution 1 for ErdosPaperI.Split.toLib_edgeMem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:59:39.100453+00:00
-- url     : https://prove2.me/submissions/5fe89fd6-58c2-4524-885d-e5dcdaabbb88

module
public import Mathlib
public import Definitions.hex_07.hex_c4.Def_ErdosPaperI_Sharp
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Definitions.hex_ff.hex_5d.Def_ErdosPaperI_StrongDuality
public import Definitions.hex_f4.hex_c6.Def_ErdosPaperI_Solution

set_option autoImplicit true
@[expose] public section
public section
open ErdosPaperI
open scoped BigOperators
open Classical Finset
attribute [instance] Split.fι
namespace ErdosPaperI
namespace Split
theorem _root_.solution (G : Split) (e : G.Edge) (T : G.Triangle) :
    G.toLib.edgeMem e T ↔ G.edgeMem e T := by
  rcases e with ⟨⟨i, j⟩, h⟩ | ⟨⟨v, x⟩, h⟩ <;> rcases T with ⟨⟨a, b, c⟩, h'⟩ | ⟨⟨w, y, z⟩, h'⟩ <;>
    exact Iff.rfl
end Split
end ErdosPaperI
