-- Prove2me | solution 1 for Noba2021.Bridges.firstCoalescenceOn
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:16:40.506715+00:00
-- url     : https://prove2.me/submissions/a7b17ea0-b9ab-4002-b6a7-ba7957c00b8c

import Mathlib
open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution (d : ℝ → ℝ) (s t : ℝ) (hst : s ≤ t)
    (hD : ∀ u ∈ Icc s t, 0 ≤ d u)
    (hR : ∀ u, ContinuousWithinAt d (Ici u) u) :
    (∀ u ∈ Icc s t, 0 < d u) ∨ ∃ r ∈ Icc s t,
      d r = 0 ∧ ∀ u ∈ Ico s r, 0 < d u := by
  let S := {u | u ∈ Icc s t ∧ d u = 0}
  by_cases h : S.Nonempty
  · right
    let r := sInf S
    have hB : BddBelow S := ⟨s,fun _ hu => hu.1.1⟩
    have hs : s ≤ r := le_csInf h (fun _ hu => hu.1.1)
    have ht : r ≤ t := by obtain ⟨u,hu⟩ := h; exact (csInf_le hB hu).trans hu.1.2
    have hz : d r = 0 := by
      by_contra hn
      have hp := lt_of_le_of_ne (hD r ⟨hs,ht⟩) (Ne.symm hn)
      have hh : ∀ᶠ u in 𝓝[Ici r] r, 0 < d u :=
        (hR r).tendsto.eventually (lt_mem_nhds hp)
      obtain ⟨e,he,hball⟩ := Metric.mem_nhdsWithin_iff.mp hh
      obtain ⟨u,hu,hur⟩ := exists_lt_of_csInf_lt h (lt_add_of_pos_right r he)
      have hul : r ≤ u := csInf_le hB hu
      have hud : dist u r < e := by
        rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hul)]
        linarith
      exact (hball ⟨hud,hul⟩).ne' hu.2
    refine ⟨r,⟨hs,ht⟩,hz,fun u hu => ?_⟩
    have hnu : d u ≠ 0 := fun he => hu.2.not_ge (csInf_le hB ⟨⟨hu.1,hu.2.le.trans ht⟩,he⟩)
    exact lt_of_le_of_ne (hD u ⟨hu.1,hu.2.le.trans ht⟩) hnu.symm
  · left
    intro u hu
    exact lt_of_le_of_ne (hD u hu) (fun he => h ⟨u,hu,he.symm⟩)
