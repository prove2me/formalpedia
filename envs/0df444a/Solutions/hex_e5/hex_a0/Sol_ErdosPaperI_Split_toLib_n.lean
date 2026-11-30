-- Prove2me | solution 1 for ErdosPaperI.Split.toLib_n
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:50:05.564107+00:00
-- url     : https://prove2.me/submissions/38426dba-c896-48de-9465-fde68387ab37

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
theorem _root_.solution (G : Split) : G.toLib.n = G.n := rfl
end Split
end ErdosPaperI
