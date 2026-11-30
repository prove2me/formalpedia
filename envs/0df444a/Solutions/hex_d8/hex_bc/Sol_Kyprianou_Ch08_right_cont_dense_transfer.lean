-- Prove2me | solution 1 for Kyprianou.Ch08.right_cont_dense_transfer
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-30T13:31:02.347928+00:00
-- url     : https://prove2.me/submissions/ce8a1887-6bda-4b3b-bfc4-897958767311

import Mathlib
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution : ∀ {α : Type} {I J : ℝ≥0 → α → ℝ} {t : ℝ≥0} {ω : α},
    ContinuousWithinAt (fun s : ℝ≥0 => I s ω) (Set.Ici t) t →
    ContinuousWithinAt (fun s : ℝ≥0 => J s ω) (Set.Ici t) t →
    (∀ q : ℚ, I ((q : ℝ).toNNReal) ω = J ((q : ℝ).toNNReal) ω) →
    I t ω = J t ω := by
  intro α I J t ω hI hJ hq
  have hcore : ∀ (f g : ℝ≥0 → α → ℝ)
      (hf : ContinuousWithinAt (fun s : ℝ≥0 => f s ω) (Set.Ici t) t)
      (hg : ContinuousWithinAt (fun s : ℝ≥0 => g s ω) (Set.Ici t) t)
      (hfg : f t ω < g t ω)
      (ha : ∀ q : ℚ, f ((q : ℝ).toNNReal) ω = g ((q : ℝ).toNNReal) ω),
      f t ω = g t ω := by
    intro f g hf hg hfg ha
    have hc1 : f t ω < (f t ω + g t ω) / 2 := by linarith
    have hc2 : (f t ω + g t ω) / 2 < g t ω := by linarith
    obtain ⟨b, htb, hFb⟩ :=
      mem_nhdsGE_iff_exists_Ico_subset.mp ((hf) (Iio_mem_nhds hc1))
    obtain ⟨b', htb', hGb⟩ :=
      mem_nhdsGE_iff_exists_Ico_subset.mp ((hg) (Ioi_mem_nhds hc2))
    have htbReal : (t : ℝ) < (b : ℝ) := NNReal.coe_lt_coe.mpr htb
    have htbReal' : (t : ℝ) < (b' : ℝ) := NNReal.coe_lt_coe.mpr htb'
    obtain ⟨r, htr, hrMin⟩ := exists_rat_btwn (lt_min htbReal htbReal')
    have hrpos : (0 : ℝ) ≤ (r : ℝ) := le_trans t.coe_nonneg (le_of_lt htr)
    have hrt : t ≤ (r : ℝ).toNNReal := by
      have h2 : (t : ℝ).toNNReal ≤ (r : ℝ).toNNReal :=
        Real.toNNReal_mono (le_of_lt htr)
      have htNN : (t : ℝ).toNNReal = t := Real.toNNReal_of_nonneg t.coe_nonneg
      rw [htNN] at h2
      exact h2
    have hrb : (r : ℝ).toNNReal < b := by
      have hlt : (r : ℝ) < (b : ℝ) :=
        lt_of_lt_of_le hrMin (min_le_left (b : ℝ) (b' : ℝ))
      have h1 : (↑((r : ℝ).toNNReal) : ℝ) < (↑b : ℝ) := by
        rw [Real.coe_toNNReal _ hrpos]
        exact hlt
      exact h1
    have hrb' : (r : ℝ).toNNReal < b' := by
      have hlt : (r : ℝ) < (b' : ℝ) :=
        lt_of_lt_of_le hrMin (min_le_right (b : ℝ) (b' : ℝ))
      have h1 : (↑((r : ℝ).toNNReal) : ℝ) < (↑b' : ℝ) := by
        rw [Real.coe_toNNReal _ hrpos]
        exact hlt
      exact h1
    have hfr : f ((r : ℝ).toNNReal) ω < (f t ω + g t ω) / 2 := hFb ⟨hrt, hrb⟩
    have hgr : (f t ω + g t ω) / 2 < g ((r : ℝ).toNNReal) ω := hGb ⟨hrt, hrb'⟩
    exact False.elim ((ne_of_lt (lt_of_lt_of_le hfr (le_of_lt hgr))) (ha r))
  by_cases hEq : I t ω = J t ω
  · exact hEq
  · rcases lt_trichotomy (I t ω) (J t ω) with hlt | hEq' | hgt
    · exact hcore I J hI hJ hlt hq
    · exact absurd hEq' hEq
    · exact (hcore J I hJ hI hgt (fun q => (hq q).symm)).symm
