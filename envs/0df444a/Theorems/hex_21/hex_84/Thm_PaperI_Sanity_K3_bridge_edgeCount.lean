-- Prove2me | Theorems.hex_21.hex_84.Thm_PaperI_Sanity_K3_bridge_edgeCount
-- name    : PaperI.Sanity.K3_bridge_edgeCount
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:08:11.426683+00:00
-- url     : https://prove2.me/theorems/21842079-667a-4f5e-8e5e-0d7af07cdece
-- title:
--   Sanity: K3 bridge edge Count
-- statement:
--   The Sanity construction uses the K3 bridge edge Count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridgeSanity.lean#L69-L72
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridgeSanity.lean#L69-L72

module
public import Mathlib
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Definitions.hex_ba.hex_f5.Def_ErdosPaperI_SimpleGraphBridgeSanity
set_option autoImplicit true
@[expose] public section
public section
open PaperI PaperI.Sanity
open Finset

theorem PaperI.Sanity.K3_bridge_edgeCount :
    (Split.ofEquiv (⊤ : SimpleGraph (Fin 3)) eK3).edgeCount =
      (⊤ : SimpleGraph (Fin 3)).edgeFinset.card := by sorry
