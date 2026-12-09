-- Prove2me | solution 1 for Noba2021.Bridges.cumulativeCashZeroOfNullCover
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:46:42.683229+00:00
-- url     : https://prove2.me/submissions/2bcf12d0-d41d-4453-84ca-9422a3c807f9

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_1c.hex_89.Thm_Noba2021_Bridges_policyRegulatorStieltjes
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (A : ℝ≥0 → ℝ) (hm : Monotone A) (h0 : 0 ≤ A 0)
    (hr : ∀ t, ContinuousWithinAt A (Ici t) t)
    (S T : Set ℝ) (h : S ∪ T = univ)
    (hS : pathMeasure A S = 0) (hT : pathMeasure A T = 0) :
    ∀ t, A t = 0 := by
  have hnull : pathMeasure A univ = 0 := h ▸ measure_union_null hS hT
  have hμ : pathMeasure A = 0 := Measure.measure_univ_eq_zero.mp hnull
  obtain ⟨B,hB0,hBA,hBμ⟩ := Noba2021.Bridges.policyRegulatorStieltjes A hm h0 hr
  have hlim : Tendsto B atBot (𝓝 0) :=
    tendsto_const_nhds.congr' ((eventually_lt_atBot (0:ℝ)).mono (fun t ht => (hB0 t ht).symm))
  intro t
  have hh := B.measure_Iic hlim (t:ℝ)
  rw [hBμ,hμ,Measure.coe_zero,Pi.zero_apply,hBA,sub_zero] at hh
  exact le_antisymm (ENNReal.ofReal_eq_zero.mp hh.symm) (h0.trans (hm bot_le))
