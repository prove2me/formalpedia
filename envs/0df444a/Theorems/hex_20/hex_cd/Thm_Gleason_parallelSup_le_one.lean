-- Prove2me | Theorems.hex_20.hex_cd.Thm_Gleason_parallelSup_le_one
-- name    : Gleason.parallelSup_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:41:11.664215+00:00
-- url     : https://prove2.me/theorems/20cd0177-e9ed-41fa-9ce4-c7cb34ba5bef
-- title:
--   Gleason: parallel Sup le one
-- statement:
--   The Gleason construction uses the parallel Sup le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/SimpleFrame.lean#L329-L333
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/SimpleFrame.lean#L329-L333

module
public import Definitions.hex_79.hex_df.Def_GleasonFinite_Gleason_Piron
public import Definitions.hex_30.hex_9c.Def_GleasonFinite_Gleason_Warmup
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Order.Basic
public import Definitions.hex_29.hex_85.Def_GleasonFinite_Gleason_SimpleFrame
set_option autoImplicit false
@[expose] public section
public section
open Matrix Real
open scoped Matrix InnerProductSpace
open Gleason
variable {p : EuclideanSpace ℝ (Fin 3)} {f : EuclideanSpace ℝ (Fin 3) → ℝ} {l : ℝ}

theorem Gleason.parallelSup_le_one (hp : ‖p‖ = 1) (h1 : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → f u ≤ 1)
    (hl : l ∈ Set.Icc (0 : ℝ) 1) : parallelSup p f l ≤ 1 := by sorry
