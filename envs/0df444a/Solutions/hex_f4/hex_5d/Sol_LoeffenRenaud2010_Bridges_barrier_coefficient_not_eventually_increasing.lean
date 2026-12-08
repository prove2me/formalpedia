-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.barrier_coefficient_not_eventually_increasing
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T10:58:59.034799+00:00
-- url     : https://prove2.me/submissions/2866093e-eea6-4308-b890-5e04223be9ca

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith

open Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution (F U V A : ℝ → ℝ) (L l : ℝ)
    (hF : Tendsto F atTop (𝓝 L)) (hU : Tendsto U atTop (𝓝 l))
    (hder : ∀ x > (0 : ℝ), HasDerivAt U (A x + L * V x) x)
    (hV : ∀ x > (0 : ℝ), 0 < V x)
    (hRatio : ∀ x > (0 : ℝ), F x = (1 - A x) / V x) :
    (∀ R > (0 : ℝ), ∃ x > R, L < F x) ∧
    (∀ R > (0 : ℝ), ¬ MonotoneOn F (Ioi R)) := by
  have cross (R : ℝ) (hR : 0 < R) : ∃ x > R, L < F x := by
    by_contra! hnone
    obtain ⟨B,hB⟩ := eventually_atTop.1
      (hU.eventually (Ioi_mem_nhds (show l-1 < l by linarith)))
    obtain ⟨C,hC⟩ := eventually_atTop.1
      (hU.eventually (Iio_mem_nhds (show l < l+1 by linarith)))
    let x := max B (max C (R+1))
    have hxB : B ≤ x := le_max_left _ _
    have hxC : C ≤ x := (le_max_left _ _).trans (le_max_right _ _)
    have hxR : R < x := (lt_add_one R).trans_le ((le_max_right _ _).trans (le_max_right _ _))
    have hX0 : 0 < x := hR.trans hxR
    have H (z : ℝ) (hz : x < z) : 1 ≤ A z + L * V z := by
      have hzR : z ∈ Ioi R := hxR.trans hz
      have hz0 : 0 < z := hR.trans hzR
      have hFL : F z ≤ L := hnone z hzR
      rw [hRatio z hz0] at hFL
      linarith [(div_le_iff₀ (hV z hz0)).1 hFL]
    have hInc : MonotoneOn (fun z => U z - z) (Icc x (x+3)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · apply (fun z hz => ?_ : ContinuousOn (fun z => U z - z) (Icc x (x+3)))
        exact ((hder z (hX0.trans_le hz.1)).sub (hasDerivAt_id z)).continuousAt.continuousWithinAt
      · intro z hz
        have hz' : z ∈ Ioo x (x+3) := by simpa only [interior_Icc] using hz
        exact ((hder z (hX0.trans hz'.1)).sub (hasDerivAt_id z)).differentiableAt.differentiableWithinAt
      · intro z hz
        have hz' : z ∈ Ioo x (x+3) := by simpa only [interior_Icc] using hz
        change 0 ≤ deriv (U - id) z
        rw [((hder z (hX0.trans hz'.1)).sub (hasDerivAt_id z)).deriv]
        exact sub_nonneg.mpr (H z hz'.1)
    have hstep := hInc ⟨le_rfl,by linarith⟩ ⟨by linarith,le_rfl⟩ (show x ≤ x+3 by linarith)
    have hLo := hB x hxB
    have hHi := hC (x+3) (by linarith)
    linarith
  refine ⟨cross,?_⟩
  intro R hR hmon
  obtain ⟨x,hx,hxF⟩ := cross R hR
  have hL : F x ≤ L :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hF ((eventually_ge_atTop x).mono (fun y hy => hmon hx (hx.trans_le hy) hy))
  exact (not_le_of_gt hxF) hL
