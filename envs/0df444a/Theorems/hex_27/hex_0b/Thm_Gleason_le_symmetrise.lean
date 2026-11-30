-- Prove2me | Theorems.hex_27.hex_0b.Thm_Gleason_le_symmetrise
-- name    : Gleason.le_symmetrise
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:14:59.773282+00:00
-- url     : https://prove2.me/theorems/270b78bb-7f5b-4402-b885-12ed17a08fd1
-- title:
--   Gleason: le symmetrise
-- statement:
--   The Gleason construction uses the le symmetrise property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Extremal.lean#L158-L162
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Extremal.lean#L158-L162

module
public import Definitions.hex_29.hex_85.Def_GleasonFinite_Gleason_SimpleFrame
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.SpecificLimits.Basic
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
set_option autoImplicit false
@[expose] public section
public section
open Matrix Real Filter Topology
open scoped Matrix InnerProductSpace
open Gleason
variable {p : EuclideanSpace ℝ (Fin 3)} {g : EuclideanSpace ℝ (Fin 3) → ℝ} {W m M : ℝ}

theorem Gleason.le_symmetrise (hp : ‖p‖ = 1) (hm : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → m ≤ g u)
    {s : EuclideanSpace ℝ (Fin 3)} (hs : ‖s‖ = 1) : 2 * m ≤ symmetrise p g s := by sorry
