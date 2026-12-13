-- Prove2me | solution 1 for RefractedLevy2010.Bridges.inclusiveEntranceClock
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:10:22.035497+00:00
-- url     : https://prove2.me/submissions/dc5550ee-383f-4ba7-9513-bdb8fbd4fa5a

import Mathlib
open Set Filter
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution (f : ℝ≥0 → ℝ) (A : Set ℝ) (hA : IsOpen A)
    (hR : ContinuousWithinAt f (Ici 0) 0) :
    (⨅ t : ℝ≥0, ⨅ (_ : 0 < t ∧ f t ∈ A), (t : ℝ≥0∞)) =
      ⨅ t : ℝ≥0, ⨅ (_ : f t ∈ A), (t : ℝ≥0∞) := by
  let C := ⨅ t : ℝ≥0, ⨅ (_ : 0 < t ∧ f t ∈ A), (t : ℝ≥0∞)
  let D := ⨅ t : ℝ≥0, ⨅ (_ : f t ∈ A), (t : ℝ≥0∞)
  change C = D
  refine le_antisymm ?_ ?_
  · apply le_iInf
    intro t
    apply le_iInf
    intro ht
    by_cases h : t = 0
    · subst t
      have hNh := (hA.mem_nhds ht)
      have hE := hR.tendsto hNh
      obtain ⟨u,hu,hU⟩ := (nhdsGE_basis 0).mem_iff.mp hE
      have hCL (s : ℝ≥0) (hs : 0 < s) (hsu : s < u) : C ≤ (s : ℝ≥0∞) :=
        (iInf_le _ s).trans (iInf_le _ ⟨hs,hU ⟨zero_le,hsu⟩⟩)
      by_contra! hn
      have huv : (0 : ℝ≥0∞) < min C (u : ℝ≥0∞) :=
        lt_min hn (ENNReal.coe_pos.mpr hu)
      obtain ⟨s,hs,hs'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp huv
      have hs0 : (0 : ℝ≥0) < s := by exact ENNReal.coe_pos.mp hs
      have hsu : s < u := ENNReal.coe_lt_coe.mp (hs'.trans_le (min_le_right _ _))
      exact (hs'.trans_le (min_le_left _ _)).not_ge (hCL s hs0 hsu)
    · exact (iInf_le _ t).trans (iInf_le _ ⟨pos_iff_ne_zero.mpr h,ht⟩)
  · exact le_iInf₂ fun t ht => (iInf_le _ t).trans (iInf_le _ ht.2)
