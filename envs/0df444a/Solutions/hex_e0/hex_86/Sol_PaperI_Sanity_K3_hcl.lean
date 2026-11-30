-- Prove2me | solution 1 for PaperI.Sanity.K3_hcl
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:06:53.159998+00:00
-- url     : https://prove2.me/submissions/5c263c41-2b14-47a4-8141-e69e7d58d88f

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
theorem _root_.solution : ∀ i j : Fin 3, i ≠ j →
    (⊤ : SimpleGraph (Fin 3)).Adj (eK3 (Sum.inl i)) (eK3 (Sum.inl j)) := by decide
end PaperI.Sanity
