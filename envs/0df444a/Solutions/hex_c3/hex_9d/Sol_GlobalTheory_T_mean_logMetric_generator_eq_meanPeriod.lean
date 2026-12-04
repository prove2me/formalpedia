-- Prove2me | solution 1 for GlobalTheory.T.mean_logMetric_generator_eq_meanPeriod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T16:02:00.713821+00:00
-- url     : https://prove2.me/submissions/4c5be710-a5fc-48da-b1b0-6d1384332904

import Mathlib
import Definitions.hex_6b.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeanLogMetricGeneratorEqMeanPeriod
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_a7.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeanLogMetricGeneratorEqMeanPeriodStatement
import Theorems.hex_e2.hex_1c.Thm_GlobalTheory_MeanPeriodGenerator_mean_logMet_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms
open scoped ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (dl : ℂ) (cD : D.what₂.Tau → ℂ), StandardLatticesGL3.Crv D cc dl → GlobalTheory.IndefiniteRowSideFullHecke.MeanPeriodLogarithms.MeanPeriodAt D cc dl → IsDgen D cD → (∀ τ, cD τ ≠ 0) ∧ ∀ (M : IntermediateField ℚ ℂ) [FiniteDimensional ℚ M], TaylorLogMetric.DataIn D (TaylorLogMetric.tor0 D cc dl) M → (∀ τ, cD τ ∈ M) → ∀ τ, (∑ ρ : M →ₐ[ℚ] ℂ, -TaylorLogMetric.logMet M (TaylorLogMetric.lamOf D cc dl) ρ (TaylorLogMetric.liftM M (cD τ))) / (Module.finrank ℚ M : ℝ) = TaylorLogMetric.logOmVal D := by
  first | exact @GlobalTheory.MeanPeriodGenerator.mean_logMet_eq | exact GlobalTheory.MeanPeriodGenerator.mean_logMet_eq | (intros; apply GlobalTheory.MeanPeriodGenerator.mean_logMet_eq <;> assumption)
end _root_.GlobalTheory.T
