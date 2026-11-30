-- Prove2me | solution 1 for ZCDPtoGDP.Sharp.eq_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:23:26.017144+00:00
-- url     : https://prove2.me/submissions/8267e79c-3ec8-4688-aa59-b829d2fb3f40

import Mathlib
import Definitions.hex_e6.hex_2f.Def_ZCDPtoGDP_Sharp_Privacy
import Definitions.hex_96.hex_ec.Def_ZCDPtoGDP_Sharp_Analysis
import Theorems.hex_32.hex_bb.Thm_ZCDPtoGDP_Sharp_Aux_phi_facts

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ZG_PHI6
open ZCDPtoGDP.Sharp

lemma G_le_one (μ α : ℝ) : gaussTradeOff μ α ≤ 1 := by
  obtain ⟨_, _, h01, _⟩ := Aux.phi_facts
  unfold gaussTradeOff
  split_ifs
  · exact le_rfl
  · norm_num
  · exact (h01 _).2.le

lemma G_nonneg (μ α : ℝ) : 0 ≤ gaussTradeOff μ α := by
  obtain ⟨_, _, h01, _⟩ := Aux.phi_facts
  unfold gaussTradeOff
  split_ifs
  · norm_num
  · exact le_rfl
  · exact (h01 _).1.le

lemma G_anti (μ p α : ℝ) (hp : 0 ≤ p) (hpa : p ≤ α) :
    gaussTradeOff μ α ≤ gaussTradeOff μ p := by
  obtain ⟨_, hsm, _, _, _, _, _, _, _, hqm, _⟩ := Aux.phi_facts
  by_cases hp0 : p ≤ 0
  · have : gaussTradeOff μ p = 1 := by simp [gaussTradeOff, hp0]
    rw [this]; exact G_le_one μ α
  by_cases ha1 : 1 ≤ α
  · have : gaussTradeOff μ α = 0 := by
      simp [gaussTradeOff, ha1, show ¬ α ≤ 0 by linarith]
    rw [this]; exact G_nonneg μ p
  push Not at hp0 ha1
  have hp1 : ¬ 1 ≤ p := by linarith
  simp only [gaussTradeOff, show ¬ α ≤ 0 by linarith, ha1.not_ge, hp1, hp0.not_ge, if_false]
  apply hsm.monotone
  have := hqm.monotoneOn (a := 1 - α) (b := 1 - p) ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ (by linarith)
  linarith

end ZG_PHI6

open ZCDPtoGDP.Sharp ZG_PHI6 in
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (μ α : ℝ) (hμ : 0 < μ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hviol : tradeOff P Q α < gaussTradeOff μ α) :
    (∀ β : ℝ, 0 < β → β < 1 →
      1 - gaussTradeOff μ β = stdNormalCDF (stdNormalQuantile β + μ)) ∧
    ∃ φ : Ω → ℝ, IsTest φ ∧ ∫ ω, φ ω ∂P ≤ α ∧ 1 - ∫ ω, φ ω ∂Q < gaussTradeOff μ α ∧
      1 - gaussTradeOff μ α < ∫ ω, φ ω ∂Q ∧
      1 - gaussTradeOff μ (∫ ω, φ ω ∂P) ≤ 1 - gaussTradeOff μ α := by
  obtain ⟨_, _, _, hneg, _, _, _, _, hq1, _⟩ := Aux.phi_facts
  refine ⟨?_, ?_⟩
  · intro β h0 h1
    simp only [gaussTradeOff, show ¬ β ≤ 0 by linarith, show ¬ 1 ≤ β by linarith, if_false]
    rw [hq1 β h0 h1, show -stdNormalQuantile β - μ = -(stdNormalQuantile β + μ) by ring, hneg]
    ring
  · have hne : Nonempty {φ : Ω → ℝ // IsTest φ ∧ ∫ ω, φ ω ∂P ≤ α} :=
      ⟨⟨fun _ => 0, ⟨measurable_const, fun _ => ⟨le_rfl, zero_le_one⟩⟩, by simpa using hα0⟩⟩
    obtain ⟨⟨φ, hφ, hP⟩, hlt⟩ := exists_lt_of_ciInf_lt hviol
    simp only at hlt
    have hp0 : 0 ≤ ∫ ω, φ ω ∂P := integral_nonneg fun ω => (hφ.2 ω).1
    exact ⟨φ, hφ, hP, hlt, by linarith, by linarith [G_anti μ _ α hp0 hP]⟩
