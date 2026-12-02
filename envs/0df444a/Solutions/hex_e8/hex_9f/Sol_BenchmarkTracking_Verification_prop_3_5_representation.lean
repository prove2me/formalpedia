-- Prove2me | solution 1 for BenchmarkTracking.Verification.prop_3_5_representation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:59:02.394284+00:00
-- url     : https://prove2.me/submissions/186064a1-3105-4275-b7fa-75d4687a9df7

import Mathlib
import Definitions.hex_a3.hex_69.Def_EthierKurtz_IsStandardBrownian
import Definitions.hex_5c.hex_90.Def_BenchmarkTracking_Verification_Model
import Definitions.hex_5a.hex_52.Def_BenchmarkTracking_Verification_Analysis
import Definitions.hex_71.hex_a4.Def_BenchmarkTracking_Verification_Representation
import Definitions.hex_0f.hex_f0.Def_BenchmarkTracking_Verification_PDE
import Theorems.hex_b2.hex_85.Thm_BenchmarkTracking_Verification_neumann_corner_incompatible

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

open BenchmarkTracking.Verification in
theorem solution {d : ℕ} (M : Params d) (hM : M.Standing) (ρ : ℝ) (hρ0 : 0 < ρ)
    {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)) (hB : EthierKurtz.IsStandardBrownian Pr B)
    (ψ : ℝ → ℝ → ℝ) (hψ : IsClassicalSol338 M ρ ψ)
    (hbdd : ∃ C : ℝ, ∀ r h : ℝ, 0 ≤ r → 0 ≤ h → |ψ r h| ≤ C) :
    ∀ r h : ℝ, 0 ≤ r → 0 ≤ h →
      expect3 M ρ Pr B r h < ∞ ∧ ψ r h = -M.beta * (expect3 M ρ Pr B r h).toReal := by
  exfalso
  obtain ⟨hC2, -, hr0, hh0⟩ := hψ
  have hβ : M.beta = 0 := neumann_corner_incompatible hC2 hr0 hh0
  have hβpos : 0 < M.beta := hM.2.2.2.2.2.2.2.1
  linarith
