-- Prove2me | solution 1 for KLP2012.refraction_value
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:22:59.922269+00:00
-- url     : https://prove2.me/submissions/88e6453a-064c-4025-ab71-5fbe3cd70ffb

import Mathlib
import Theorems.hex_21.hex_2b.Thm_KLP2012_Bridges_refractionValueFromKilledOccupation
import Theorems.hex_b7.hex_8c.Thm_KLP2012_Bridges_valueBelowThreshold
import Definitions.hex_c3.hex_38.Def_KLP2012_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open KLP2012
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (δ : ℝ) (hδ : Standing X δ)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (Wtilde : ℝ → ℝ)
    (hWtilde : IsScale (fun θ => X.ψ θ - δ*θ) q Wtilde)
    (p φ : ℝ) (hp : IsRoot X.ψ q p)
    (hφ : IsRoot (fun θ => X.ψ θ - δ*θ) q φ)
    (b : ℝ) (hb : 0 ≤ b) (hpos : 0 < hFunction Wtilde W q δ φ b)
    (U : ℝ → ℝ≥0 → Ω → ℝ) (hU : RefractionFamily X δ b U) :
    (∀ x ≥ (0 : ℝ),
        strategyValue X q x δ (refractionRate b δ (U x)) =
          refractionValue Wtilde W q δ φ b x) ∧
      (∀ x ≥ (0 : ℝ), x ≤ b →
        refractionValue Wtilde W q δ φ b x =
          W x / hFunction Wtilde W q δ φ b) := by

  exact ⟨KLP2012.Bridges.refractionValueFromKilledOccupation X hX δ hδ q hq W hW Wtilde hWtilde p φ hp hφ b hb hpos U hU,
    fun x _ hxb=>KLP2012.Bridges.valueBelowThreshold W Wtilde q δ φ b x hWtilde.1 hxb⟩

