-- Prove2me | solution 1 for ErdosPaperI.IsSplit.toLib
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:59:49.481516+00:00
-- url     : https://prove2.me/submissions/de0dd120-e6bd-448e-95d4-215d331fbe7a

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
namespace IsSplit
theorem _root_.solution {V : Type*} {G : SimpleGraph V} (hG : IsSplit G) : PaperI.IsSplit G :=
  let ⟨P⟩ := hG
  ⟨⟨P.clique, P.independent, P.isClique, P.isIndepSet, P.disjoint, P.cover⟩⟩
end IsSplit
end ErdosPaperI
