-- Prove2me | solution 1 for Erdos183.log_le_paletteLogWidth
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-08-04T00:27:27.65675+00:00
-- url     : https://prove2.me/submissions/d0c714b0-325f-4ed4-97c7-45be7dee9823

import Definitions.hex_c9.hex_c4.Def_erdos183_core
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Filter Finset SimpleGraph
open scoped Topology

open Erdos183

theorem solution (H : ℕ) :
    Real.log (H : ℝ) ≤ (paletteLogWidth H : ℝ) := by
  calc
    Real.log (H : ℝ) ≤ (⌈Real.log (H : ℝ)⌉₊ : ℝ) :=
      Nat.le_ceil _
    _ ≤ (paletteLogWidth H : ℝ) := by
      exact_mod_cast (Nat.le_max_right 2 ⌈Real.log (H : ℝ)⌉₊)
