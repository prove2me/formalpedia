-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.m4ArbitraryHistoryBellmanUpper
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:58:20.281035+00:00
-- url     : https://prove2.me/submissions/18f523e6-7c50-4807-a929-7c911aa62d64

import Theorems.hex_71.hex_fc.Thm_Renaud2019_Parisian_Bridges_m4FiniteStoppingWeightedTransition
import Theorems.hex_8f.hex_b5.Thm_Renaud2019_Parisian_Bridges_m4FiniteBellmanTelescope
import Theorems.hex_f2.hex_3d.Thm_Renaud2019_Parisian_Bridges_m4BellmanStepExpectation
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Probability.Process.Stopping

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal BigOperators
noncomputable section
set_option autoImplicit false

/-- Bellman envelopes bound finite-grid policies using arbitrary stopped
information at every node. The transition formula uses the observable
post-payment state and elapsed discount, not a purported restart of the
full policy; the continuation kernels act only on the Lévy increments. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (n : ℕ)
    (s : ℕ → Ω → ℝ≥0) (hS : ∀ i, IsStoppingTime 𝓕 (fun ω => (s i ω : WithTop ℝ≥0)))
    (w : ℕ → Ω → ℝ≥0∞) (hw : ∀ i, Measurable[(hS i).measurableSpace] (w i))
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable[(hS i).measurableSpace] (X i))
    (d : ℕ → Ω → ℝ) (hd : ∀ i, Measurable[(hS i).measurableSpace] (d i))
    (V : ℕ → ℝ → ℝ≥0∞)
    (G : ℕ → ℝ × (ℝ≥0 → ℝ) → ℝ≥0∞) (hG : ∀ i, Measurable (G i))
    (hStep : ∀ i < n, ∀ ω, w (i+1) ω*V (i+1) (X (i+1) ω) =
      w i ω * G i (X i ω-d i ω, fun u => L.X (s i ω+u) ω-L.X (s i ω) ω))
    (hBellman : ∀ i < n, ∀ ω, ENNReal.ofReal (d i ω) +
      (∫⁻ ξ, G i (X i ω-d i ω, fun u => L.X u ξ) ∂P) ≤ V i (X i ω)) :
    (∫⁻ ω, ∑ i ∈ Finset.range n, w i ω*ENNReal.ofReal (d i ω) ∂P) ≤
      ∫⁻ ω, w 0 ω * V 0 (X 0 ω) ∂P := by
  let cash (i : ℕ) (ω : Ω) := w i ω*ENNReal.ofReal (d i ω)
  let future (i : ℕ) (ω : Ω) := w i ω*V i (X i ω)
  have hc (i : ℕ) : Measurable (cash i) :=
    ((hw i).mul (hd i).ennreal_ofReal).mono (hS i).measurableSpace_le le_rfl
  have H (i : ℕ) (hi : i < n) :
      (∫⁻ ω, cash i ω+future (i+1) ω ∂P) ≤ ∫⁻ ω, future i ω ∂P := by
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
    exact Bridges.m4BellmanStepExpectation P (w i) (fun ω => ENNReal.ofReal (d i ω))
      Z C (fun z => V i z.1) (future (i+1)) (hc i) hK (hBellman i hi)
  have h := Bridges.m4FiniteBellmanTelescope P n cash future hc H
  exact (le_self_add : (∫⁻ ω, ∑ i ∈ Finset.range n, cash i ω ∂P) ≤ _).trans h
