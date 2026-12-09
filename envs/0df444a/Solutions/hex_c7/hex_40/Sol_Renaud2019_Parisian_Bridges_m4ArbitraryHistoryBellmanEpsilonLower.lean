-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.m4ArbitraryHistoryBellmanEpsilonLower
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:47:04.284797+00:00
-- url     : https://prove2.me/submissions/a6463671-c32e-491a-8574-b89fd63a43c9

import Theorems.hex_71.hex_fc.Thm_Renaud2019_Parisian_Bridges_m4FiniteStoppingWeightedTransition
import Theorems.hex_b1.hex_3d.Thm_Renaud2019_Parisian_Bridges_m4FiniteBellmanEpsilonTelescope
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Probability.Process.Stopping

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal BigOperators
noncomputable section
set_option autoImplicit false

/-- A measurable feedback policy whose one-step actions ε-maximise the
Bellman step attains the finite-horizon value up to n*ε. The result uses
the genuine stopped-state conditional increment law. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (n : ℕ) (ε : ℝ≥0∞)
    (s : ℕ → Ω → ℝ≥0) (hS : ∀ i, IsStoppingTime 𝓕 (fun ω => (s i ω : WithTop ℝ≥0)))
    (w : ℕ → Ω → ℝ≥0∞) (hw : ∀ i, Measurable[(hS i).measurableSpace] (w i))
    (hw1 : ∀ i ω, w i ω ≤ 1)
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable[(hS i).measurableSpace] (X i))
    (d : ℕ → Ω → ℝ) (hd : ∀ i, Measurable[(hS i).measurableSpace] (d i))
    (V : ℕ → ℝ → ℝ≥0∞) (hTerm : ∀ z, V n z = 0)
    (G : ℕ → ℝ × (ℝ≥0 → ℝ) → ℝ≥0∞) (hG : ∀ i, Measurable (G i))
    (hStep : ∀ i < n, ∀ ω, w (i+1) ω*V (i+1) (X (i+1) ω) =
      w i ω * G i (X i ω-d i ω, fun u => L.X (s i ω+u) ω-L.X (s i ω) ω))
    (hBellman : ∀ i < n, ∀ ω, V i (X i ω) ≤ ENNReal.ofReal (d i ω) +
      (∫⁻ ξ, G i (X i ω-d i ω, fun u => L.X u ξ) ∂P) + ε) :
    (∫⁻ ω, w 0 ω * V 0 (X 0 ω) ∂P) ≤
      (∫⁻ ω, ∑ i ∈ Finset.range n, w i ω*ENNReal.ofReal (d i ω) ∂P) + (n:ℝ≥0∞)*ε := by
  letI : IsProbabilityMeasure P := L.isProbability
  let cash (i : ℕ) (ω : Ω) := w i ω*ENNReal.ofReal (d i ω)
  let future (i : ℕ) (ω : Ω) := w i ω*V i (X i ω)
  have hc (i : ℕ) : Measurable (cash i) :=
    ((hw i).mul (hd i).ennreal_ofReal).mono (hS i).measurableSpace_le le_rfl
  have H (i : ℕ) (hi : i < n) :
      (∫⁻ ω, future i ω ∂P) ≤ (∫⁻ ω, cash i ω+future (i+1) ω ∂P)+ε := by
    let Z (ω : Ω) := (X i ω,d i ω)
    let G' (z : (ℝ × ℝ) × (ℝ≥0 → ℝ)) := G i (z.1.1-z.1.2,z.2)
    let C (z : ℝ × ℝ) := ∫⁻ ξ, G' (z,fun u => L.X u ξ) ∂P
    have hz : Measurable[(hS i).measurableSpace] Z := (hX i).prodMk (hd i)
    have hg' : Measurable G' := (hG i).comp
      ((measurable_fst.fst.sub measurable_fst.snd).prodMk measurable_snd)
    have hK : (∫⁻ ω, future (i+1) ω ∂P) = ∫⁻ ω, w i ω*C (Z ω) ∂P := by
      calc
        _ = ∫⁻ ω, w i ω*G' (Z ω,fun u => L.X (s i ω+u) ω-L.X (s i ω) ω) ∂P :=
          lintegral_congr (hStep i hi)
        _ = _ := Bridges.m4FiniteStoppingWeightedTransition L (s i) (hS i) (w i) (hw i) Z hz G' hg'
    have hε : (∫⁻ _ : Ω, ε ∂P) = ε := by simp
    rw [lintegral_add_left (hc i),hK,←lintegral_add_left (hc i),←hε,
      ←lintegral_add_right _ measurable_const]
    apply lintegral_mono
    intro ω
    have h : w i ω*V i (X i ω) ≤ w i ω*(ENNReal.ofReal (d i ω)+C (Z ω)+ε) :=
      mul_le_mul_right (hBellman i hi ω) (w i ω)
    rw [mul_add,mul_add] at h
    exact h.trans (add_le_add_right ((mul_le_mul_left (hw1 i ω) ε).trans_eq (one_mul ε)) _)
  have h := Bridges.m4FiniteBellmanEpsilonTelescope P n cash future ε hc H
  simpa only [future,hTerm,mul_zero,lintegral_zero,add_zero] using h
