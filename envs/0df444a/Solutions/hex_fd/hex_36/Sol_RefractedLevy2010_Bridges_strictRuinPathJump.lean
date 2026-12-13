-- Prove2me | solution 1 for RefractedLevy2010.Bridges.strictRuinPathJump
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T11:40:26.21862+00:00
-- url     : https://prove2.me/submissions/203d166f-8db7-4054-8fa1-d94962514af6

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} (U : ℝ≥0 → Ω → ℝ) (ω : Ω) (a : ℝ) (ha : 0 < a)
    (hr : ∀ t, ContinuousWithinAt (fun s => U s ω) (Ici t) t)
    (hl : ∀ t > 0, ∃ l, Tendsto (fun s => U s ω) (𝓝[<] t) (𝓝 l))
    (t : ℝ≥0) (ht : 0 < t)
    (hstop : (t : ℝ≥0∞) ≤ min (lower U 0 ω) (upper U a ω))
    (hneg : U t ω < 0) :
    lower U 0 ω = (t : ℝ≥0∞) ∧ (t : ℝ≥0∞) < upper U a ω ∧
      leftValue U t ω ∈ Icc 0 a ∧ U t ω-leftValue U t ω < 0 := by
  have hLle : (t : ℝ≥0∞) ≤ lower U 0 ω := hstop.trans (min_le_left _ _)
  have hUle : (t : ℝ≥0∞) ≤ upper U a ω := hstop.trans (min_le_right _ _)
  have hLeq : lower U 0 ω = (t : ℝ≥0∞) := le_antisymm
    ((iInf_le _ t).trans (iInf_le _ ⟨ht,hneg⟩)) hLle
  have hUstrict : (t : ℝ≥0∞) < upper U a ω := by
    by_contra H
    have heq : upper U a ω = (t : ℝ≥0∞) := le_antisymm (le_of_not_gt H) hUle
    have HN := (hr t).tendsto (Iio_mem_nhds (hneg.trans ha))
    obtain ⟨u,hu,hslice⟩ := (nhdsGE_basis t).mem_iff.mp HN
    have hLt : upper U a ω < (u : ℝ≥0∞) := by rwa [heq,ENNReal.coe_lt_coe]
    obtain ⟨s,hs⟩ : ∃ s : ℝ≥0, (⨅ (_ : 0 < s ∧ a < U s ω), (s : ℝ≥0∞)) < (u : ℝ≥0∞) :=
      iInf_lt_iff.mp hLt
    obtain ⟨hsAbove,hsu⟩ := iInf_lt_iff.mp hs
    have hts : t ≤ s := by
      exact ENNReal.coe_le_coe.mp (hUle.trans ((iInf_le _ s).trans (iInf_le _ hsAbove)))
    exact (hslice ⟨hts,ENNReal.coe_lt_coe.mp hsu⟩).not_ge hsAbove.2.le
  haveI : NeBot (𝓝[<] t) := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  obtain ⟨v,hv⟩ := hl t ht
  have hLeft : leftValue U t ω = v := by
    rw [leftValue,if_neg ht.ne',hv.liminf_eq]
  have hnear : ∀ᶠ s in 𝓝[<] t, 0 < s ∧ s < t := by
    have hh : ∀ᶠ s in 𝓝[<] t, s ∈ Ioi (0 : ℝ≥0) := nhdsWithin_le_nhds (Ioi_mem_nhds ht)
    exact hh.and self_mem_nhdsWithin
  have hVals : ∀ᶠ s in 𝓝[<] t, U s ω ∈ Icc 0 a := by
    filter_upwards [hnear] with s hs
    constructor
    · by_contra H
      have hL : lower U 0 ω ≤ (s : ℝ≥0∞) :=
        (iInf_le _ s).trans (iInf_le _ ⟨hs.1,lt_of_not_ge H⟩)
      exact (ENNReal.coe_lt_coe.mpr hs.2).not_ge (hLle.trans hL)
    · by_contra H
      have hU : upper U a ω ≤ (s : ℝ≥0∞) :=
        (iInf_le _ s).trans (iInf_le _ ⟨hs.1,lt_of_not_ge H⟩)
      exact (ENNReal.coe_lt_coe.mpr hs.2).not_ge (hUle.trans hU)
  have hvI : v ∈ Icc 0 a := isClosed_Icc.mem_of_tendsto hv hVals
  exact ⟨hLeq,hUstrict,by rwa [hLeft],by rw [hLeft]; linarith [hvI.1]⟩
