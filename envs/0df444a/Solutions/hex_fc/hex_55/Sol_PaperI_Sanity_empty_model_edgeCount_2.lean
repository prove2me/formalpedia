-- Prove2me | solution 2 for PaperI.Sanity.empty_model_edgeCount
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:29:13.079807+00:00
-- url     : https://prove2.me/submissions/4424b028-a8f1-47e6-b501-52777b0c526f

module
public import Mathlib
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Definitions.hex_ba.hex_f5.Def_ErdosPaperI_SimpleGraphBridgeSanity
set_option autoImplicit true
@[expose] public section
public section
open PaperI PaperI.Sanity
open Finset
theorem solution : (Split.ofEquiv (⊥ : SimpleGraph (Fin 2)) eEmpty).edgeCount = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
