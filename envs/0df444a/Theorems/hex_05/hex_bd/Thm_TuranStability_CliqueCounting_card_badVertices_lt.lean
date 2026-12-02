-- Prove2me | Theorems.hex_05.hex_bd.Thm_TuranStability_CliqueCounting_card_badVertices_lt
-- name    : TuranStability.CliqueCounting.card_badVertices_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T10:46:41.084244+00:00
-- url     : https://prove2.me/theorems/05bdbc76-45f4-5c28-9cbe-174f666f2dbd
-- title:
--   Clique Counting: card bad Vertices lt
-- statement:
--   Vertices of `S` with fewer than `d · #T` neighbours in `T` form a set of size `< η · #S`,
--   provided all large subsets of `S` have density at least `d` to `T`.
--
--   Source: https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/StabilityLib/CliqueCounting.lean#L40-L65
-- source:
--   https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/StabilityLib/CliqueCounting.lean#L40-L65

module
public import Mathlib
public import Definitions.hex_92.hex_87.Def_TuranStability_CliqueCounting
set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open CliqueCounting
variable {α : Type*} (G : SimpleGraph α) [DecidableRel G.Adj]

theorem TuranStability.CliqueCounting.card_badVertices_lt {η d : ℝ} (hd : 0 < d) {S T : Finset α} (hT : η * #T ≤ #T)
    (h : ∀ A ⊆ S, η * #S ≤ #A → η * #T ≤ #T → d ≤ G.edgeDensity A T) :
    (#{x ∈ S | (#{y ∈ T | G.Adj x y} : ℝ) < d * #T} : ℝ) < η * #S := by sorry

alias «CliqueCounting».«card_badVertices_lt» := TuranStability.CliqueCounting.card_badVertices_lt
