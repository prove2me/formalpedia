-- Prove2me | solution 1 for Kyprianou.Ch05.creepingDensityBoundaryFromMeasureIdentityV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T21:07:12.077805+00:00
-- url     : https://prove2.me/submissions/4077f868-8bc6-4e9b-922a-3e5923a8593c

import Mathlib
import Theorems.hex_eb.hex_03.Thm_Kyprianou_Ch05_creepingDensityFromMeasureIdentityV1
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05 Classical

theorem solution
    (p : ℝ → ℝ) (V : Measure ℝ) (d : ℝ)
    (hV : V ≠ 0)
    (hNonneg : ∀ x : ℝ, 0 < x → 0 ≤ p x)
    (hMeas : Measurable (fun x : ℝ => if 0 < x then p x else 0))
    (hProp : (∃ x : ℝ, 0 < x ∧ 0 < p x) →
      ContinuousOn p (Ioi 0) ∧ (∀ x : ℝ, 0 < x → 0 < p x) ∧
      Tendsto p (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds 1))
    (hId : ((volume : Measure ℝ).restrict (Ioi 0)).withDensity
      (fun x => ENNReal.ofReal (p x)) = ENNReal.ofReal d • V) :
    (d = 0 → ∀ x : ℝ, 0 < x → p x = 0) ∧
    (0 < d → ∃ u : ℝ → ℝ, ContinuousOn u (Ioi 0) ∧
      (∀ x : ℝ, 0 < x → 0 < u x) ∧
      V = ((volume : Measure ℝ).restrict (Ioi 0)).withDensity
        (fun x => ENNReal.ofReal (u x)) ∧
      (∀ x : ℝ, 0 < x → p x = d * u x) ∧
      Tendsto u (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds (1 / d))) := by
  have h := creepingDensityFromMeasureIdentityV1 p V d hV hNonneg hMeas
    (fun hp => ⟨(hProp hp).1, (hProp hp).2.1⟩) hId
  refine ⟨h.1, ?_⟩
  intro hd
  obtain ⟨u, hu, hpos, hmeasure, hpoint⟩ := h.2 hd
  have hex : ∃ x : ℝ, 0 < x ∧ 0 < p x := by
    refine ⟨1, zero_lt_one, ?_⟩
    rw [hpoint 1 zero_lt_one]
    exact mul_pos hd (hpos 1 zero_lt_one)
  refine ⟨u, hu, hpos, hmeasure, hpoint, ?_⟩
  have hl := ((hProp hex).2.2).div_const d
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [hpoint x hx]
  exact mul_div_cancel_left₀ (u x) (ne_of_gt hd)
