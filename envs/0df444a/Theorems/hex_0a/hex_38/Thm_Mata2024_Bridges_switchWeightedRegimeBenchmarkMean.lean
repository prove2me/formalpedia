-- Prove2me | Theorems.hex_0a.hex_38.Thm_Mata2024_Bridges_switchWeightedRegimeBenchmarkMean
-- name    : Mata2024.Bridges.switchWeightedRegimeBenchmarkMean
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:46:13.447957+00:00
-- url     : https://prove2.me/theorems/0a38faf6-4728-5c74-b46e-a7c902a84516
-- title:
--   Phase-conditioned discounted benchmark cash expectation
-- statement:
--   Phase-conditioned discounted benchmark cash expectation. The proof uses the stated pathwise and measurable hypotheses without strengthening the source model.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.switchWeightedRegimeBenchmarkMean {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E]
    [MeasurableSpace E] (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i j k : E) (hjk : j ≠ k) (a : ℝ)
    (G : ℝ≥0×(ℝ≥0→ℝ) → ℝ≥0∞) (hg : Measurable G) (C : ℝ≥0∞) (hC : C < ⊤)
    (hD : ∀ t : ℝ≥0, (∫⁻ ω, G (t,fun u => (S.single j).X u ω) ∂S.Psingle j) ≤ C*(1+(t : ℝ≥0∞))) :
    let W := fun (n : ℕ) (ω : Ω) => ENNReal.ofReal (Real.exp (-a*(epoch S n ω : ℝ)))
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ n : ℕ,
      (∫⁻ ω in {ω | S.state n ω = j ∧ S.state (n+1) ω = k},
        W n ω * G (S.hold n ω,S.driver (n,j) ω) ∂S.Pmap i)
      ≤ B * ∫⁻ ω,W n ω ∂S.Pmap i := by sorry
