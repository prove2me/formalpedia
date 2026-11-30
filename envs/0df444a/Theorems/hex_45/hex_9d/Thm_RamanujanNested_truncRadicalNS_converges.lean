-- Prove2me | Theorems.hex_45.hex_9d.Thm_RamanujanNested_truncRadicalNS_converges
-- name    : RamanujanNested.truncRadicalNS_converges
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:01:11.85784+00:00
-- url     : https://prove2.me/theorems/459d16ca-ebbf-5449-86c2-c58fdf703f6c
-- title:
--   Ramanujan Nested: trunc Radical NS converges
-- statement:
--   **Existence of a limit, signed family, any root order `n ≥ 2`, both
--   parities.** Generalizes `UnboundedChain.lean`'s `classicalRadical_converges`
--   to arbitrary `n`, for the family that makes the identity chain (Part 1)
--   exact.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/IdentityChainNthRoot.lean#L312-L323
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/IdentityChainNthRoot.lean#L312-L323

module
public import Mathlib
public import Definitions.hex_91.hex_80.Def_RamanujanNested_IdentityChainNthRoot
set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Finset
open Filter Topology

theorem RamanujanNested.truncRadicalNS_converges {n : ℕ} (hn : 2 ≤ n) {N : ℝ} (hN : 2 ≤ N) :
    ∃ L : ℝ, Tendsto (truncRadicalNS n N) atTop (𝓝 L) ∧ 1 ≤ L ∧ L ≤ N := by sorry
