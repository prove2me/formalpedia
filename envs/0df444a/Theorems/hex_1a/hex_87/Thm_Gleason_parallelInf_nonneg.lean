-- Prove2me | Theorems.hex_1a.hex_87.Thm_Gleason_parallelInf_nonneg
-- name    : Gleason.parallelInf_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:41:53.424816+00:00
-- url     : https://prove2.me/theorems/1a8710a2-9bbe-4fbe-bf0b-ce57108d0c0f
-- title:
--   Gleason: parallel Inf nonneg
-- statement:
--   The Gleason construction uses the parallel Inf nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/SimpleFrame.lean#L335-L340
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/SimpleFrame.lean#L335-L340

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

theorem Gleason.parallelInf_nonneg (hp : ‖p‖ = 1)
    (h0 : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → 0 ≤ f u) (hl : l ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ parallelInf p f l := by sorry
