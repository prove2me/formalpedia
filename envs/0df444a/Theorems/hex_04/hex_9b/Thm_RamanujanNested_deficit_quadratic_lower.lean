-- Prove2me | Theorems.hex_04.hex_9b.Thm_RamanujanNested_deficit_quadratic_lower
-- name    : RamanujanNested.deficit_quadratic_lower
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:54:40.213798+00:00
-- url     : https://prove2.me/theorems/049bcd19-71a1-410d-bff0-df07bd7861a7
-- title:
--   Ramanujan Nested: deficit quadratic lower
-- statement:
--   **Telescoping `deficit_growth` over `j` steps.** The product
--   `∏_{i=0}^{j-1} (N₀+i+1)/(N₀+i-1)` telescopes — numerators `N₀+1,…,N₀+j`,
--   denominators `N₀-1,…,N₀+j-2` — to exactly `(N₀+j)(N₀+j-1) / (N₀(N₀-1))`,
--   proved here by induction via `quad_step`.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/HerschfeldClosure.lean#L179-L196
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/HerschfeldClosure.lean#L179-L196

module
public import Definitions.hex_63.hex_99.Def_RamanujanNested_UnboundedChain
public import Mathlib
public import Definitions.hex_38.hex_00.Def_RamanujanNested_HerschfeldClosure
set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Filter Topology

theorem RamanujanNested.deficit_quadratic_lower {N₀ : ℝ} (hN₀ : 2 ≤ N₀) :
    ∀ j : ℕ, deficit N₀ * ((N₀ + (j : ℝ)) * (N₀ + (j : ℝ) - 1)) / (N₀ * (N₀ - 1)) ≤
      deficit (N₀ + (j : ℝ)) := by sorry
