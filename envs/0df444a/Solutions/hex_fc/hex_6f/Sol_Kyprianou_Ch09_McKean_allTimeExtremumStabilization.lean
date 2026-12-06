-- Prove2me | solution 1 for Kyprianou.Ch09.McKean.allTimeExtremumStabilization
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T04:22:01.143776+00:00
-- url     : https://prove2.me/submissions/5b8969fa-ef73-491c-b09f-cec6eba54168

import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic

open Set Filter
open scoped NNReal
set_option autoImplicit false

/-- A path starting at zero and drifting away from its relevant extremum
realizes the entire extremum over some compact time interval. This is
the appropriate deterministic bridge for the discount-zero horizon. -/
theorem solution (f : ℝ≥0 → ℝ) (h0 : f 0 = 0)
    (hBounds : ∀ T : ℝ≥0, BddBelow (f '' Icc 0 T) ∧ BddAbove (f '' Icc 0 T)) :
    (Tendsto f atTop atTop → ∃ T : ℝ≥0,
      BddBelow (range f) ∧ sInf (range f) = sInf (f '' Icc 0 T)) ∧
    (Tendsto f atTop atBot → ∃ T : ℝ≥0,
      BddAbove (range f) ∧ sSup (range f) = sSup (f '' Icc 0 T)) := by
  refine ⟨?_,?_⟩
  · intro h
    obtain ⟨T,hT⟩ := (tendsto_atTop_atTop.mp h) 0
    let I := sInf (f '' Icc 0 T)
    have hI0 : I ≤ 0 := h0 ▸ csInf_le (hBounds T).1 ⟨0,⟨le_rfl, zero_le⟩,rfl⟩
    have hLower : I ∈ lowerBounds (range f) := by
      rintro _ ⟨t,rfl⟩
      rcases le_total t T with ht | ht
      · exact csInf_le (hBounds T).1 ⟨t,⟨zero_le,ht⟩,rfl⟩
      · exact hI0.trans (hT t ht)
    refine ⟨T, ⟨I,hLower⟩, le_antisymm ?_ (le_csInf (range_nonempty f) hLower)⟩
    have hne : (f '' Icc 0 T).Nonempty := ⟨f 0,0,⟨le_rfl,zero_le⟩,rfl⟩
    apply le_csInf hne
    rintro _ ⟨t,ht,rfl⟩
    exact csInf_le ⟨I,hLower⟩ ⟨t,rfl⟩
  · intro h
    obtain ⟨T,hT⟩ := (tendsto_atTop_atBot.mp h) 0
    let I := sSup (f '' Icc 0 T)
    have hI0 : 0 ≤ I := h0 ▸ le_csSup (hBounds T).2 ⟨0,⟨le_rfl,zero_le⟩,rfl⟩
    have hUpper : I ∈ upperBounds (range f) := by
      rintro _ ⟨t,rfl⟩
      rcases le_total t T with ht | ht
      · exact le_csSup (hBounds T).2 ⟨t,⟨zero_le,ht⟩,rfl⟩
      · exact (hT t ht).trans hI0
    refine ⟨T, ⟨I,hUpper⟩, le_antisymm (csSup_le (range_nonempty f) hUpper) ?_⟩
    have hne : (f '' Icc 0 T).Nonempty := ⟨f 0,0,⟨le_rfl,zero_le⟩,rfl⟩
    apply csSup_le hne
    rintro _ ⟨t,ht,rfl⟩
    exact le_csSup ⟨I,hUpper⟩ ⟨t,rfl⟩
