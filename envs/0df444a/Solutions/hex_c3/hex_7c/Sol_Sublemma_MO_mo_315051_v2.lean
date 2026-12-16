-- Prove2me | solution 1 for Sublemma.MO.mo_315051_v2
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T20:59:30.853351+00:00
-- url     : https://prove2.me/submissions/a71ea0d2-58ab-402c-a43c-b494201877e2

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_44.hex_f6.Def_Sublemma_Defs_mo_315051

set_option autoImplicit false

open Sublemma.Defs.mo_315051
open MeasureTheory Set

theorem solution : ∀ (K : ℕ → Set ℝ)
    (_hc : ∀ i, IsClosed (K i))
    (_hn : ∀ i, volume (K i) = 0) (s : Set ℝ)
    (_hs : s ⊆ ⋃ i, K i),
    @MeasurableSet ℝ (MeasurableSpace.generateFrom jordan) s := by
  intro K hc hn s hs
  let piece (i n : ℕ) := (s ∩ K i) ∩ Icc (-(n:ℝ)) n
  have hcover : s = ⋃ i, ⋃ n, piece i n := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp (hs hx)
      obtain ⟨n,hn⟩ := exists_nat_ge |x|
      exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨n,⟨⟨hx,hi⟩,abs_le.mp hn⟩⟩⟩
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      obtain ⟨n,hh⟩ := mem_iUnion.mp hi
      exact hh.1.1
  have hj (i n : ℕ) : piece i n ∈ jordan := by
    refine ⟨(isCompact_Icc : IsCompact (Icc (-(n:ℝ)) n)).isBounded.subset inter_subset_right,?_⟩
    have hsub : frontier (piece i n) ⊆ K i :=
      frontier_subset_closure.trans (closure_minimal (inter_subset_left.trans inter_subset_right) (hc i))
    exact le_antisymm ((measure_mono hsub).trans_eq (hn i)) bot_le
  rw [hcover]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun n =>
    MeasurableSpace.measurableSet_generateFrom (hj i n)
