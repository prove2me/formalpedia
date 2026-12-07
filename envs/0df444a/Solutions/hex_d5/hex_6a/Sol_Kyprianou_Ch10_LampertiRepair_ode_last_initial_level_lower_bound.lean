-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.ode_last_initial_level_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T07:26:25.771762+00:00
-- url     : https://prove2.me/submissions/7ab64b05-8ed6-4316-945b-2f2e9dd239e5

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact

open Set
set_option autoImplicit false

theorem solution (f : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hF : ContinuousOn f (Ici 0))
    (hf : ∀ t > 0, DifferentiableAt ℝ f t)
    (hD : ∀ t > 0, f t ≤ f 0 → -C ≤ deriv f t)
    (t : ℝ) (ht : 0 ≤ t) :
    f 0 - C*t ≤ f t := by
  by_cases h : f 0 ≤ f t
  · linarith [mul_nonneg hC ht]
  have hEnd : f t < f 0 := lt_of_not_ge h
  let S := (Icc 0 t) ∩ f ⁻¹' {f 0}
  have h0 : (0 : ℝ) ∈ S := by simp [S,ht]
  have hClosed : IsClosed S :=
    (hF.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hCompact : IsCompact S := isCompact_Icc.of_isClosed_subset hClosed inter_subset_left
  obtain ⟨r, hrS, hrMax⟩ := hCompact.exists_isGreatest ⟨0,h0⟩
  have hr0 : 0 ≤ r := hrS.1.1
  have hrt : r ≤ t := hrS.1.2
  have hrF : f r = f 0 := hrS.2
  have hFle : ∀ s ∈ Icc r t, f s ≤ f 0 := by
    intro s hs
    by_contra! hgt
    have hrs : r < s := lt_of_le_of_ne hs.1 (fun e => hgt.ne (e ▸ hrF).symm)
    have hCont : ContinuousOn f (Icc s t) :=
      hF.mono (fun _ z => hr0.trans (hs.1.trans z.1))
    obtain ⟨v,hv,hvF⟩ :=
      intermediate_value_Icc' hs.2 hCont (show f 0 ∈ Icc (f t) (f s) from ⟨hEnd.le,hgt.le⟩)
    have hVS : v ∈ S := ⟨⟨hr0.trans (hs.1.trans hv.1),hv.2⟩,hvF⟩
    exact (hrs.trans_le hv.1).not_ge (hrMax hVS)
  let g (s : ℝ) := f s + C*s
  have hg (s : ℝ) (hs : 0 < s) : HasDerivAt g (deriv f s + C) s := by
    have H := (hf s hs).hasDerivAt.add ((hasDerivAt_id s).const_mul C)
    change HasDerivAt g (deriv f s + C * 1) s at H
    simpa only [mul_one] using H
  have hGo : ContinuousOn g (Icc r t) :=
    (hF.mono (fun _ hs => hr0.trans hs.1)).add (continuous_const.mul continuous_id).continuousOn
  have hm : MonotoneOn g (Icc r t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hGo ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      exact (hg s (hr0.trans_lt hs.1)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hg s (hr0.trans_lt hs.1)).deriv]
      linarith [hD s (hr0.trans_lt hs.1) (hFle s ⟨hs.1.le,hs.2.le⟩)]
  have H := hm (show r ∈ Icc r t from ⟨le_rfl,hrt⟩) (show t ∈ Icc r t from ⟨hrt,le_rfl⟩) hrt
  dsimp only [g] at H
  rw [hrF] at H
  linarith [mul_nonneg hC hr0]
