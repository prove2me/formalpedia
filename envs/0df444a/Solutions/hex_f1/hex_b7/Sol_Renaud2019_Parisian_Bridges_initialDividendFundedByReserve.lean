-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.initialDividendFundedByReserve
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T02:34:39.340556+00:00
-- url     : https://prove2.me/submissions/6a5e3e7c-9dc8-4430-b28c-f0f27d2ea85b

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_4f.hex_22.Thm_AvramDividend_Classical_dividendMeasure_singleton_eq_rightLimit_sub
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (D : ℝ≥0 → Ω → ℝ) (x : ℝ) (hD : IsParisianPolicy L x D) (ω : Ω) :
    let d := rightLimit D 0 ω
    let U := riskProcess L x D
    U 0 ω = x ∧ 0 ≤ d ∧ d ≤ max 0 x ∧
      |x-d| ≤ |x| ∧ dividendMeasure D ω {(0:ℝ)} = ENNReal.ofReal d := by
  dsimp only
  let d := rightLimit D 0 ω
  let U := riskProcess L x D
  have he : U 0 ω = x := by simp [U,riskProcess,L.X_zero,hD.1.1 ω]
  have hD₀ : D 0 ω ≤ d := by
    exact le_csInf (Set.range_nonempty _) (fun y ⟨s,hs⟩ => hs ▸ hD.1.2.1 ω s.2.le)
  rw [hD.1.1 ω] at hD₀
  have hFund := hD.2.2.1 ω 0
  change d-D 0 ω ≤ max 0 (U 0 ω) at hFund
  rw [hD.1.1 ω,sub_zero,he] at hFund
  refine ⟨he,hD₀,hFund,?_,?_⟩
  · change |x-d| ≤ |x|
    rcases le_total x 0 with hx|hx
    · have h := le_antisymm (by simpa only [max_eq_left hx] using hFund) hD₀
      simp [h]
    · have h := sub_nonneg.mpr (by simpa only [max_eq_right hx] using hFund)
      rw [abs_of_nonneg h,abs_of_nonneg hx]
      exact sub_le_self _ hD₀
  · have H := dividendMeasure_singleton_eq_rightLimit_sub D hD.1 ω 0
    simpa only [hD.1.1 ω,NNReal.coe_zero,sub_zero] using H
