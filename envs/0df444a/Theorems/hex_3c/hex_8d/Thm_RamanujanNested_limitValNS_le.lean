-- Prove2me | Theorems.hex_3c.hex_8d.Thm_RamanujanNested_limitValNS_le
-- name    : RamanujanNested.limitValNS_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T06:54:03.823008+00:00
-- url     : https://prove2.me/theorems/3c8d9e22-522a-4af7-8fcf-3a2201b086f3
-- title:
--   Ramanujan Nested: limit Val NS le
-- statement:
--   The Ramanujan Nested construction uses the limit Val NS le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/IdentityChainNthRoot.lean#L345-L346
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/IdentityChainNthRoot.lean#L345-L346

module
public import Mathlib
public import Definitions.hex_91.hex_80.Def_RamanujanNested_IdentityChainNthRoot
set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Finset
open Filter Topology

theorem RamanujanNested.limitValNS_le {n : ℕ} (hn : 2 ≤ n) {N : ℝ} (hN : 2 ≤ N) : limitValNS n N ≤ N := by sorry
