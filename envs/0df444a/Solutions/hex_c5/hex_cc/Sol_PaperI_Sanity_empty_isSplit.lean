-- Prove2me | solution 1 for PaperI.Sanity.empty_isSplit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:10:41.684575+00:00
-- url     : https://prove2.me/submissions/17ef781f-da7f-48e3-8f07-adcf65e9d7d6

module
public import Mathlib
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Definitions.hex_ba.hex_f5.Def_ErdosPaperI_SimpleGraphBridgeSanity

set_option autoImplicit true
@[expose] public section
public section
open PaperI PaperI.Sanity
open Finset
namespace PaperI.Sanity
theorem _root_.solution : IsSplit (⊥ : SimpleGraph (Fin 2)) :=
  ⟨{ clique := ∅, independent := Set.univ,
     isClique := Set.pairwise_empty _,
     isIndepSet := fun _ _ _ _ _ h => h,
     disjoint := Set.empty_disjoint _,
     cover := Set.empty_union _ }⟩
end PaperI.Sanity
