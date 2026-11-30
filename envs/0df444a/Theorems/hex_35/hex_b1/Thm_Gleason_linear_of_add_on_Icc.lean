-- Prove2me | Theorems.hex_35.hex_b1.Thm_Gleason_linear_of_add_on_Icc
-- name    : Gleason.linear_of_add_on_Icc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:30:54.62926+00:00
-- url     : https://prove2.me/theorems/35b19533-a65e-57bb-a8a4-86f082acd83d
-- title:
--   Gleason: linear of add on Icc
-- statement:
--   An additive function on `[0, 1]` that is bounded there is linear: `g a = a · g 1`. The
--   additivity is extended to all of `ℝ` by `x ↦ g (fract x) + ⌊x⌋ g 1`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Warmup.lean#L46-L119
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Warmup.lean#L46-L119

module
public import Definitions.hex_f2.hex_1b.Def_GleasonFinite_Gleason_Polarization
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Definitions.hex_30.hex_9c.Def_GleasonFinite_Gleason_Warmup
set_option autoImplicit false
@[expose] public section
public section
open Gleason

theorem Gleason.linear_of_add_on_Icc {g : ℝ → ℝ} (hg0 : g 0 = 0)
    (hadd : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b ≤ 1 → g (a + b) = g a + g b)
    {K : ℝ} (hK : ∀ a, a ∈ Set.Icc (0 : ℝ) 1 → |g a| ≤ K) :
    ∀ a, a ∈ Set.Icc (0 : ℝ) 1 → g a = a * g 1 := by sorry
