-- Prove2me | solution 1 for Kyprianou.Ch05.shiftedHitClockAddV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T10:31:34.247764+00:00
-- url     : https://prove2.me/submissions/87840bd9-8ae8-418e-98b1-335f83839d27

import Mathlib.Data.ENNReal.Operations
import Mathlib.Topology.Instances.NNReal.Lemmas
open Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Translate the time set by a fixed nonnegative amount. Addition by a finite extended nonnegative real commutes with infima, including the empty-set convention. -/
theorem solution
    (f : ℝ≥0 → ℝ) (s a : ℝ≥0) (U : Set ℝ) :
    sInf ((fun t : ℝ≥0 => (t : ℝ≥0∞)) '' {t | s + a ≤ t ∧ f t ∈ U}) =
      (s : ℝ≥0∞) +
        sInf ((fun u : ℝ≥0 => (u : ℝ≥0∞)) '' {u | a ≤ u ∧ f (s + u) ∈ U}) := by
  let B : Set ℝ≥0∞ := (fun u : ℝ≥0 => (u : ℝ≥0∞)) '' {u | a ≤ u ∧ f (s + u) ∈ U}
  have he : (fun t : ℝ≥0 => (t : ℝ≥0∞)) '' {t | s + a ≤ t ∧ f t ∈ U} =
      (fun z : ℝ≥0∞ => (s : ℝ≥0∞) + z) '' B := by
    ext z
    constructor
    · rintro ⟨t, ⟨ht, hf⟩, rfl⟩
      have hs : s ≤ t := (le_add_of_nonneg_right zero_le).trans ht
      have hsum : s + (t - s) = t := add_tsub_cancel_of_le hs
      refine ⟨((t - s : ℝ≥0) : ℝ≥0∞), ⟨t - s, ⟨le_tsub_of_add_le_left ht, ?_⟩, rfl⟩, ?_⟩
      · simpa only [hsum] using hf
      · change (s : ℝ≥0∞) + ((t - s : ℝ≥0) : ℝ≥0∞) = (t : ℝ≥0∞)
        rw [← ENNReal.coe_add, hsum]
    · rintro ⟨z, ⟨u, ⟨hu, hf⟩, rfl⟩, rfl⟩
      exact ⟨s + u, ⟨add_le_add_right hu s, hf⟩, ENNReal.coe_add s u⟩
  rw [he, ENNReal.add_sInf]
  apply le_antisymm
  · refine le_iInf₂ fun z hz => ?_
    exact sInf_le ⟨z, hz, rfl⟩
  · refine le_sInf ?_
    rintro _ ⟨z, hz, rfl⟩
    exact iInf₂_le z hz

