-- Prove2me | solution 1 for CarbonPricingTraffic.theorem_4_2_explicit_price_spread
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T10:28:06.97331+00:00
-- url     : https://prove2.me/submissions/7aefa900-87a5-46bb-8e3a-2c9e5ce6b2e0

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_cd.hex_ea.Thm_CarbonPricingTraffic_lemma_3_1_wardrop_existence
import Theorems.hex_6b.hex_88.Thm_CarbonPricingTraffic_section_7_diminishing_returns_monotone

open CarbonPricingTraffic in
theorem solution (N : Inst) (τ : N.Flow → N.Flow)
    (hτ : ContinuousOn τ N.feasible)
    (hmon : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible, 0 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g0 : N.Path → ℝ) (B : ℝ) (z : N.Flow) (hz : z ∈ N.feasible) (hzB : N.G1 g0 z < B)
    (t : ℝ) (ht : 0 < t)
    (hbig : ∑ i, N.d i * (Finset.univ.sup' Finset.univ_nonempty (fun p : N.P i => τ z ⟨i, p⟩) -
        Finset.univ.inf' Finset.univ_nonempty (fun p : N.P i => τ z ⟨i, p⟩)) <
      t * (B - N.G1 g0 z)) :
    (N.WE1 τ g0 t).Nonempty ∧ ∀ x ∈ N.WE1 τ g0 t, N.G1 g0 x < B := by
  refine ⟨?_, fun x hx => ?_⟩
  · have hpc : ContinuousOn (Inst.pricedCost τ (N.single g0) (fun _ => t)) N.feasible := by
      refine continuousOn_pi.2 fun ip => ?_
      have hc : ContinuousOn (fun y : N.Flow => ∑ j : Unit, (fun _ => t) j * N.single g0 j y ip)
          N.feasible := by
        show ContinuousOn (fun _ : N.Flow => ∑ j : Unit, t * g0 ip) N.feasible
        exact continuousOn_const
      exact ((continuous_apply ip).comp_continuousOn hτ).add hc
    obtain ⟨x, -, -, hW⟩ := lemma_3_1_wardrop_existence N _ hpc
    exact ⟨x, hW⟩
  · obtain ⟨h1, h2, -⟩ := section_7_diminishing_returns_monotone N τ hmon g0 t ht x hx z hz
    nlinarith
