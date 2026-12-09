-- Prove2me | Theorems.hex_3b.hex_fe.Thm_Noba2021_Bridges_generatorPatchRightContinuous
-- name    : Noba2021.Bridges.generatorPatchRightContinuous
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T19:33:30.73881+00:00
-- url     : https://prove2.me/theorems/3bfee16d-f3c6-5862-b9ae-2174148a20d1
-- title:
--   The exterior generator patched to zero on the interior is right continuous and locally bounded
-- statement:
--   At zero choose its correct right trace, preserving all positive-reserve values and uniformly bounding compact smoothing windows.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.generatorPatchRightContinuous (g : ℝ → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hg : ContinuousOn g (Ici a))
    (hInterior : ∀ x∈Ioo 0 a,g x=0) :
    let G (x : ℝ) := if a ≤ x then g x else 0
    Measurable G ∧ (∀ x>0,G x=g x) ∧
      (∀ x ≥ 0, ContinuousWithinAt G (Ici x) x) ∧
      ∀ B ≥ 0, ∃ C ≥ 0, ∀ x∈Icc (0:ℝ) B, |G x|≤C := by sorry
