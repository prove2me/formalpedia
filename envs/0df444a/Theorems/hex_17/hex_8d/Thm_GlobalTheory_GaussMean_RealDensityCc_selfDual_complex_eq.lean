-- Prove2me | Theorems.hex_17.hex_8d.Thm_GlobalTheory_GaussMean_RealDensityCc_selfDual_complex_eq
-- name    : GlobalTheory.GaussMean.RealDensityCc.selfDual_complex_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:05:03.293532+00:00
-- url     : https://prove2.me/theorems/178db71c-ff68-5ade-b6aa-0552ff503ce2
-- title:
--   Real Density Cc: self Dual complex eq
-- statement:
--   The Real Density Cc construction uses the self Dual complex eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ArchimedeanDensityProductTestFunctionAtSign.lean#L17-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ArchimedeanDensityProductTestFunctionAtSign.lean#L17-L31

import Mathlib
import Definitions.hex_e1.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SiegelMeanCc
import Definitions.hex_de.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SelfDualMeasureGaussian
import Definitions.hex_07.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SelfDualMeasureRealDiagonal
import Definitions.hex_61.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ComplexCoordinatesMeasurePreserving
import Definitions.hex_42.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaussianQuadricDensityExistsPosContinuous
import Definitions.hex_97.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ArchimedeanDensityProductTestFunctionAtSign
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.GaussMean GlobalTheory.GaussMean.RealDensityCc
open GlobalTheory.GaussMean.RealDensity GlobalTheory.GaussMean.Density Filter Topology

theorem GlobalTheory.GaussMean.RealDensityCc.selfDual_complex_eq {ι : Type} [Fintype ι] {n : ℕ} (d : ι → Fin n → ℝ) (hd : ∀ v i, d v i ≠ 0)
    (μ : Measure (ι → Fin n → ℂ))
    (h : SelfDual μ (fun x y => Complex.exp (2 * Real.pi * Complex.I *
      ((∑ v, ∑ i, d v i * ((x v i).re * (y v i).re + (x v i).im * (y v i).im) : ℝ) : ℂ)))) :
    μ = ENNReal.ofReal (∏ v, ∏ i, |d v i|) • (volume : Measure (ι → Fin n → ℂ)) := by sorry
