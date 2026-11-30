-- Prove2me | Theorems.hex_02.hex_cb.Thm_GraphBlocks_isNonseparable_singleton
-- name    : GraphBlocks.isNonseparable_singleton
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:42:52.506757+00:00
-- url     : https://prove2.me/theorems/02cb499c-b10b-5613-902a-cb858d985a45
-- title:
--   Graph Blocks: is Nonseparable singleton
-- statement:
--   The Graph Blocks construction uses the is Nonseparable singleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L212-L215
-- source:
--   https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L212-L215

module
public import Mathlib
public import Definitions.hex_1c.hex_4d.Def_ChoosabilityLib_ErdosRubinTaylor
public import Definitions.hex_64.hex_32.Def_ChoosabilityLib_Blocks
set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open GraphBlocks
variable {V : Type*} (G : SimpleGraph V)
open ErdosRubinTaylor
variable {G}

theorem GraphBlocks.isNonseparable_singleton (a : V) : IsNonseparable G {a} := by sorry
