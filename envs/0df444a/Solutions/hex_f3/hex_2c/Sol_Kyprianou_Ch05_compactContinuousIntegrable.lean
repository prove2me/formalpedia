-- Prove2me | solution 1 for Kyprianou.Ch05.compactContinuousIntegrable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:05:56.529163+00:00
-- url     : https://prove2.me/submissions/9329eab8-2580-4827-ad2a-45ff7477268f

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
open MeasureTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch05
set_option autoImplicit false

theorem solution (μ : Measure Real) [IsFiniteMeasure μ]
    (hs : ∀ᵐ z ∂μ, z ∈ Icc (0 : Real) 1)
    (hi : ∀ n : Nat, Integrable (fun z : Real => z^n) μ)
    (f : Real → Real) (hf : Continuous f) : Integrable f μ := by
  obtain ⟨C,hC⟩ := (isCompact_Icc.image hf).bddAbove
  obtain ⟨D,hD⟩ := (isCompact_Icc.image hf).bddBelow
  apply Integrable.of_bound hf.aestronglyMeasurable (max |C| |D|)
  filter_upwards [hs] with z hz
  have hz' : f z ∈ f '' Icc (0 : Real) 1 := ⟨z,hz,rfl⟩
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · exact le_trans (neg_le_neg (le_max_right _ _)) (le_trans (neg_abs_le D) (hD hz'))
  · exact le_trans (hC hz') (le_trans (le_abs_self C) (le_max_left _ _))
