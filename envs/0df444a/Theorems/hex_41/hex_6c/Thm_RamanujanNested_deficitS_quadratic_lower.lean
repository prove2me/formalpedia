-- Prove2me | Theorems.hex_41.hex_6c.Thm_RamanujanNested_deficitS_quadratic_lower
-- name    : RamanujanNested.deficitS_quadratic_lower
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T06:57:23.63207+00:00
-- url     : https://prove2.me/theorems/416cb4ea-c8d4-481b-9648-e1e3076d5366
-- title:
--   Ramanujan Nested: deficit S quadratic lower
-- statement:
--   The Ramanujan Nested construction uses the deficit S quadratic lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/IdentityChainNthRoot.lean#L523-L540
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/IdentityChainNthRoot.lean#L523-L540

module
public import Mathlib
public import Definitions.hex_91.hex_80.Def_RamanujanNested_IdentityChainNthRoot
set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Finset
open Filter Topology

theorem RamanujanNested.deficitS_quadratic_lower {n : ℕ} (hn : 2 ≤ n) (hne : Even n) {N₀ : ℝ} (hN₀ : 2 ≤ N₀) :
    ∀ j : ℕ, deficitS n N₀ * ((N₀ + (j : ℝ)) * (N₀ + (j : ℝ) - 1)) / (N₀ * (N₀ - 1)) ≤
      deficitS n (N₀ + (j : ℝ)) := by sorry
