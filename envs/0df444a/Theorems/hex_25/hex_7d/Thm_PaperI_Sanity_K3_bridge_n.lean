-- Prove2me | Theorems.hex_25.hex_7d.Thm_PaperI_Sanity_K3_bridge_n
-- name    : PaperI.Sanity.K3_bridge_n
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:08:17.612054+00:00
-- url     : https://prove2.me/theorems/257d60a2-ccce-42ac-aeec-c94f9a30a765
-- title:
--   Sanity: K3 bridge n
-- statement:
--   The Sanity construction uses the K3 bridge n property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridgeSanity.lean#L74-L75
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridgeSanity.lean#L74-L75

module
public import Mathlib
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Definitions.hex_ba.hex_f5.Def_ErdosPaperI_SimpleGraphBridgeSanity
set_option autoImplicit true
@[expose] public section
public section
open PaperI PaperI.Sanity
open Finset

theorem PaperI.Sanity.K3_bridge_n : (Split.ofEquiv (⊤ : SimpleGraph (Fin 3)) eK3).n = Fintype.card (Fin 3) := by sorry
