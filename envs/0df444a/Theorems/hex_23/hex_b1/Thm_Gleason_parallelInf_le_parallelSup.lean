-- Prove2me | Theorems.hex_23.hex_b1.Thm_Gleason_parallelInf_le_parallelSup
-- name    : Gleason.parallelInf_le_parallelSup
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:41:51.409658+00:00
-- url     : https://prove2.me/theorems/23b13b3c-8bad-52af-a8f9-d1d2e0b059e1
-- title:
--   Gleason: parallel Inf le parallel Sup
-- statement:
--   The Gleason construction uses the parallel Inf le parallel Sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/SimpleFrame.lean#L342-L347
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/SimpleFrame.lean#L342-L347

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

theorem Gleason.parallelInf_le_parallelSup (hp : ‖p‖ = 1)
    (h0 : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → 0 ≤ f u)
    (h1 : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → f u ≤ 1) (hl : l ∈ Set.Icc (0 : ℝ) 1) :
    parallelInf p f l ≤ parallelSup p f l := by sorry
