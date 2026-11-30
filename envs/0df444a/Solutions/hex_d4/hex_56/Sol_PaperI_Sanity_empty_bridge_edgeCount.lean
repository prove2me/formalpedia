-- Prove2me | solution 1 for PaperI.Sanity.empty_bridge_edgeCount
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:11:36.264924+00:00
-- url     : https://prove2.me/submissions/7ad1b02e-b33f-4ec6-a73a-d2a2e171d37e

module
public import Mathlib
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Definitions.hex_ba.hex_f5.Def_ErdosPaperI_SimpleGraphBridgeSanity
public import Theorems.hex_45.hex_cf.Thm_PaperI_Sanity_empty_hcl
public import Theorems.hex_7f.hex_f5.Thm_PaperI_Sanity_empty_hind
public import Theorems.hex_e7.hex_a1.Thm_PaperI_Split_edgeCount_eq
public import Theorems.hex_0d.hex_6b.Thm_PaperI_Split_ofEquiv_edgeCount_eq


set_option autoImplicit true
@[expose] public section
public section
open PaperI PaperI.Sanity
open Finset
namespace PaperI.Sanity
theorem _root_.solution :
    (Split.ofEquiv (⊥ : SimpleGraph (Fin 2)) eEmpty).edgeCount =
      (⊥ : SimpleGraph (Fin 2)).edgeFinset.card := by
  convert Split.ofEquiv.edgeCount_eq empty_hcl empty_hind
end PaperI.Sanity
