-- Prove2me | Theorems.hex_23.hex_da.Thm_Renaud2019_Parisian_Bridges_cutoffPrimitiveAverageGeneratorDomain
-- name    : Renaud2019.Parisian.Bridges.cutoffPrimitiveAverageGeneratorDomain
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T04:07:23.264569+00:00
-- url     : https://prove2.me/theorems/23da65b1-5193-57de-96df-b7c39694e693
-- title:
--   Cutoff primitive average generator domain
-- statement:
--   The cutoff primitive average generator domain step of the Parisian verification proof, under the stated hypotheses.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_9b.hex_8d.Thm_Renaud2019_Parisian_Bridges_positiveShiftAverageContDiff
import Theorems.hex_e3.hex_a2.Thm_Renaud2019_Parisian_Bridges_continuousShiftIntegralBound
import Theorems.hex_49.hex_78.Thm_Renaud2019_Parisian_Bridges_continuousPrimitiveGeneratorFromFit
import Theorems.hex_7b.hex_02.Thm_Renaud2019_Parisian_Bridges_primitiveDerivativeUnderShiftAverage
import Theorems.hex_e6.hex_29.Thm_Renaud2019_Parisian_Bridges_compactContinuousDerivativeLipschitz
import Theorems.hex_94.hex_a4.Thm_Renaud2019_Parisian_Bridges_integrableJumpEnvelopeOnBand
import Theorems.hex_ff.hex_aa.Thm_Renaud2019_Parisian_Bridges_shiftedJumpProductIntegrable
import Theorems.hex_0d.hex_f6.Thm_Renaud2019_Parisian_Bridges_averageGeneratorDerivativeOfDomain
import Theorems.hex_a9.hex_27.Thm_AvramDividend_Classical_levy_negative_jump_measure_sFinite
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.cutoffPrimitiveAverageGeneratorDomain {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (F g ρ : ℝ → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hρ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) ρ)
    (hρS : ∀ t ∉ Ioo 0 ε, ρ t = 0) (hρI : IntegrableOn ρ (Ioo 0 ε))
    (hF : ∀ y, HasDerivAt F (g y) y) (hg : Continuous g) (hSg : HasCompactSupport g)
    (MF : ℝ≥0) (hLF : LipschitzWith MF F)
    (N M : ℝ) (hN : 0 ≤ N) (hM : 0 ≤ M) (hNb : ∀ y, ‖F y‖ ≤ N) (hMb : ∀ y, ‖g y‖ ≤ M)
    (hFit : ¬ L.BoundedVariation → ContDiff ℝ 1 g) :
    let A (f : ℝ → ℝ) (y : ℝ) := ∫ t in Ioo 0 ε, ρ t*f (y+t)
    (∀ y, IntegrableOn (fun t => ρ t*(L.generator F (y+t))) (Ioo 0 ε)) ∧
    ∀ x, HasDerivAt (A (L.generator F)) (L.generator (A g) x) x := by sorry
