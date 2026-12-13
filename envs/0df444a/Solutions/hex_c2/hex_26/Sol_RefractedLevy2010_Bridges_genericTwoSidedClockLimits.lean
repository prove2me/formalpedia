-- Prove2me | solution 1 for RefractedLevy2010.Bridges.genericTwoSidedClockLimits
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:56:57.61978+00:00
-- url     : https://prove2.me/submissions/fabfa6cc-876e-4128-8630-f7b52318666a

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_d3.hex_21.Thm_RefractedLevy2010_Bridges_genericUpperClockLimits

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : ℝ≥0 → Ω → ℝ) (Un : ℕ → ℝ≥0 → Ω → ℝ)
    (hU : ∀ a,AEMeasurable (upper U a) P) (hL : ∀ l,AEMeasurable (lower U l) P)
    (hlim : UniformOnCompacts P Un U) :
    ∃ Bₗ Bᵤ : Set ℝ, Bₗ.Countable ∧ Bᵤ.Countable ∧
      ∀ l ∉ Bₗ, ∀ a ∉ Bᵤ, ∀ᵐ ω ∂P,
        Tendsto (fun n => lower (Un n) l ω) atTop (𝓝 (lower U l ω)) ∧
        Tendsto (fun n => upper (Un n) a ω) atTop (𝓝 (upper U a ω)) := by
  let Neg (V : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) := -V t ω
  have hEq (V : ℝ≥0 → Ω → ℝ) (l : ℝ) : upper (Neg V) l = lower V (-l) := by
    funext ω
    have H (r : ℝ) : (l < -r) ↔ (r < -l) := ⟨fun h => by linarith,fun h => by linarith⟩
    simp only [upper,lower,Neg,H]
  have hN : UniformOnCompacts P (fun n => Neg (Un n)) (Neg U) := by
    intro T
    filter_upwards [hlim T] with ω hω
    intro e he
    obtain ⟨N,hN⟩ := hω e he
    refine ⟨N,?_⟩
    intro n hn t ht
    simpa only [Neg,neg_sub_neg,abs_sub_comm] using hN n hn t ht
  obtain ⟨Bᵤ,hBu,hU'⟩ := Bridges.genericUpperClockLimits P U Un hU hlim
  obtain ⟨B',hB',h'⟩ := Bridges.genericUpperClockLimits P (Neg U) (fun n => Neg (Un n))
    (fun a => by rw [hEq]; exact hL _) hN
  let Bₗ := (fun t : ℝ => -t) ⁻¹' B'
  refine ⟨Bₗ,Bᵤ,hB'.preimage (fun a b h => neg_inj.mp h),hBu,?_⟩
  intro l hl a ha
  have hLL := h' (-l) hl
  simp_rw [hEq,neg_neg] at hLL
  exact hLL.and (hU' a ha)
