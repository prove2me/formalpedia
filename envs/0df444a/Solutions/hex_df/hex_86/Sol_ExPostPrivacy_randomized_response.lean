-- Prove2me | solution 1 for ExPostPrivacy.randomized_response
-- status  : ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T04:30:17.099043+00:00
-- url     : https://prove2.me/submissions/52233bd5-351a-45fd-af2d-d2aac13287d2

import Theorems.hex_58.hex_21.Thm_ExPostPrivacy_conversion
import Theorems.hex_60.hex_d8.Thm_ZCDPtoGDP_Sharp_Aux_rr_zcdp
import Theorems.hex_52.hex_47.Thm_ZCDPtoGDP_Sharp_Aux_bern_renyi
open MeasureTheory ProbabilityTheory PrivInfoHier.Main ZCDPtoGDP.Sharp ExPostPrivacy
open scoped ENNReal NNReal

theorem solution (t β : ℝ) (hb : 0 < β) (hb' : β < 1) :
    let ρ := t * Real.tanh (t/2)
    let M := fun b : Bool => randResp t b
    PairZ (M true) (M false) ρ ∧
    ContinualCounting.IsApproxDP (fun b b' : Bool => b ≠ b') M (convert ρ β) β := by

  let ρ := t * Real.tanh (t/2)
  let M := fun b : Bool => randResp t b
  have hr : 0 ≤ ρ := by
    unfold ρ
    rw [Real.tanh_eq_sinh_div_cosh]
    rcases le_total t 0 with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos h
        (div_nonpos_of_nonpos_of_nonneg (Real.sinh_nonpos_iff.mpr (by linarith))
          (Real.cosh_pos _).le)
    · exact mul_nonneg h
        (div_nonneg (Real.sinh_nonneg_iff.mpr (by linarith)) (Real.cosh_pos _).le)
  have hz : PairZ (M true) (M false) ρ := fun a ha => Aux.rr_zcdp t a ha
  have hbern (u : ℝ) : IsProbabilityMeasure (bern (Real.sigmoid u)) :=
    (Aux.bern_renyi _ 0 2 (Real.sigmoid_nonneg u) (Real.sigmoid_le_one u)
      le_rfl zero_le_one (by norm_num)).1
  have hM (b : Bool) : IsProbabilityMeasure (M b) := by
    cases b
    · exact hbern (-t)
    · exact hbern t
  have hgood (b b' : Bool) (h : b ≠ b') : Approx (M b) (M b') ρ 0 := by
    refine ⟨M b,M b',hM b,hM b',le_rfl,zero_le_one,by simp,by simp,?_⟩
    cases b <;> cases b'
    · exact (h rfl).elim
    · exact fun a ha => (hz a ha).symm
    · exact hz
    · exact (h rfl).elim
  refine ⟨hz,?_⟩
  simpa only [zero_add] using conversion (fun i j => i ≠ j) M hM ρ 0 β hr
    le_rfl hb hb' hgood
