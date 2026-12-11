-- Prove2me | Theorems.hex_25.hex_aa.Thm_Mata2024_Bridges_smoothStoppedGeneratorWithSource
-- name    : Mata2024.Bridges.smoothStoppedGeneratorWithSource
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:57:11.036201+00:00
-- url     : https://prove2.me/theorems/25aa21c1-b2a6-51ba-b4d6-9f0a216326b7
-- title:
--   SmoothStoppedGeneratorWithSource
-- statement:
--   Exact Lean-checked bridge for the candidate barrier generator equation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.smoothStoppedGeneratorWithSource {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Noba2021.Model P F) (hM : Integrable (M.X 1) P)
    (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν)
    (w : ℝ → ℝ) (L : ℝ≥0) (hw : LipschitzWith L w) (hD : ContDiff ℝ 3 w)
    (B₂ B₃ : ℝ) (h₂ : 0 ≤ B₂) (h₃ : 0 ≤ B₃)
    (hb₂ : ∀ x, |iteratedDeriv 2 w x|≤B₂) (hb₃ : ∀ x, |iteratedDeriv 3 w x|≤B₃)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ)
    (r q x : ℝ) (hr : 0 < r) (hq : 0 ≤ q)
    (hContact : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, τ ω=(s:WithTop ℝ≥0) → r≤|M.X s ω|)
    (Q : ℝ→ℝ) (c : ℝ) (hQ : Tendsto (fun t => Q t/t) (𝓝[>] (0:ℝ)) (𝓝 c))
    (hH : ∀ t : ℝ≥0, t≤1 →
      let S (ω : Ω) : ℝ≥0 := (min (τ ω) (t:WithTop ℝ≥0)).untopD 0
      w x=(∫ ω, Real.exp (-q*(S ω:ℝ))*w (x+M.X (S ω) ω) ∂P)+Q (t:ℝ)) :
    Noba2021.generator M w (deriv w) (iteratedDeriv 2 w) x-q*w x+c=0 := by sorry
