-- Prove2me | Theorems.hex_19.hex_0f.Thm_PaperI_Sanity_star_card_edgeFinset
-- name    : PaperI.Sanity.star_card_edgeFinset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:08:30.887446+00:00
-- url     : https://prove2.me/theorems/190f6da8-a787-491e-a9db-3dd6cc49665b
-- title:
--   Sanity: star card edge Finset
-- statement:
--   The Sanity construction uses the star card edge Finset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridgeSanity.lean#L140-L140
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridgeSanity.lean#L140-L140

module
public import Mathlib
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Definitions.hex_ba.hex_f5.Def_ErdosPaperI_SimpleGraphBridgeSanity
set_option autoImplicit true
@[expose] public section
public section
open PaperI PaperI.Sanity
open Finset

theorem PaperI.Sanity.star_card_edgeFinset : star.edgeFinset.card = 3 := by sorry
