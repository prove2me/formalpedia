-- Prove2me | Theorems.hex_1f.hex_53.Thm_Gleason_latitude_neg
-- name    : Gleason.latitude_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:31:56.355628+00:00
-- url     : https://prove2.me/theorems/1f536990-a065-5f90-85e6-c36f780cd2f2
-- title:
--   Gleason: latitude neg
-- statement:
--   The Gleason construction uses the latitude neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/SimpleFrame.lean#L76-L77
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/SimpleFrame.lean#L76-L77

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
variable {p s : EuclideanSpace ℝ (Fin 3)}

theorem Gleason.latitude_neg (p s : EuclideanSpace ℝ (Fin 3)) : latitude p (-s) = latitude p s := by sorry
