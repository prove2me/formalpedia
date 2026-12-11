-- Prove2me | solution 1 for Mata2024.Bridges.switchRestartWeightedWords
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:46:32.018857+00:00
-- url     : https://prove2.me/submissions/59f6cefd-5826-4883-9aba-52c6b01250d8

import Theorems.hex_85.hex_eb.Thm_Mata2024_Bridges_chainCylinderRestart
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i j : E) (c : ℕ → E) (hc : c 0 = j) (ψ : ℕ → ℝ → ℝ≥0∞) (hψ : ∀ k, Measurable (ψ k))
    (w : ℝ≥0 → ℝ≥0∞) (hw : Measurable w) (n : ℕ) :
    let G (m : ℕ) (ω : Ω) := ∏ k ∈ Finset.range n,
      if S.state (m+k+1) ω = c (k+1) then ψ k (S.hold (m+k) ω : ℝ) else 0
    let B : Set Ω := {ω | S.state 1 ω = j}
    (∫⁻ ω in B,w (S.hold 0 ω)*G 1 ω ∂S.Pmap i) =
      (∫⁻ ω in B,w (S.hold 0 ω) ∂S.Pmap i)*(∫⁻ ω,G 0 ω ∂S.Pmap j) := by
  dsimp only
  let G (m : ℕ) (ω : Ω) := ∏ k ∈ Finset.range n,
    if S.state (m+k+1) ω = c (k+1) then ψ k (S.hold (m+k) ω : ℝ) else 0
  let B : Set Ω := {ω | S.state 1 ω = j}
  let P := S.Pmap j
  let B0 : Set Ω := {ω | S.state 0 ω = j}
  let W (a : (Fin 2 → E)×(Fin 1→ℝ≥0)) := w (a.2 0)
  have hW : Measurable W := hw.comp ((measurable_pi_apply 0).comp measurable_snd)
  let K := ∏ k ∈ Finset.range n,
    if c k = c (k+1) then 0 else
      ENNReal.ofReal (S.rate (c k) (c (k+1))/exitRate S (c k)) *
        ∫⁻ t,ψ k t ∂expMeasure (exitRate S (c k))
  have h₁ := Mata2024.Bridges.chainCylinderRestart S hS i 1 c ψ hψ W hW n
  have H (ω : Ω) : W (chainHistory S 1 ω) = w (S.hold 0 ω) := rfl
  change (∫⁻ ω in {ω | S.state 1 ω = c 0},W (chainHistory S 1 ω)*G 1 ω ∂S.Pmap i) =
    (∫⁻ ω in {ω | S.state 1 ω = c 0},W (chainHistory S 1 ω) ∂S.Pmap i)*K at h₁
  simp_rw [hc,H] at h₁
  have h₂ := Mata2024.Bridges.chainCylinderRestart S hS j 0 c ψ hψ (fun _ => 1) measurable_const n
  change (∫⁻ ω in {ω | S.state 0 ω = c 0},(1:ℝ≥0∞)*G 0 ω ∂P) =
    (∫⁻ _ in {ω | S.state 0 ω = c 0},(1:ℝ≥0∞) ∂P)*K at h₂
  rw [hc] at h₂
  have hB : ∀ᵐ ω ∂P, ω ∈ B0 := (hS.2.2.2.2.2.2.1 j).mono (fun ω h => h.1)
  have hBP : P.restrict B0 = P := Measure.restrict_eq_self_of_ae_mem hB
  letI : IsProbabilityMeasure P := (hS.2.2.1 j).2.1
  change (∫⁻ ω in B0,(1:ℝ≥0∞)*G 0 ω ∂P) = (∫⁻ _ in B0,(1:ℝ≥0∞) ∂P)*K at h₂
  rw [hBP] at h₂
  simp only [one_mul,lintegral_const,measure_univ] at h₂
  change (∫⁻ ω in B,w (S.hold 0 ω)*G 1 ω ∂S.Pmap i) =
    (∫⁻ ω in B,w (S.hold 0 ω) ∂S.Pmap i)*(∫⁻ ω,G 0 ω ∂P)
  rw [h₂]
  exact h₁
