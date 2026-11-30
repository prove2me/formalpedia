-- Prove2me | Theorems.hex_2b.hex_9b.Thm_GlobalTheory_Tube_chart_image
-- name    : GlobalTheory.Tube.chart_image
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:09:20.190922+00:00
-- url     : https://prove2.me/theorems/2b9b8444-a17c-5972-96ca-b74fce0a5d4b
-- title:
--   Tube: chart image
-- statement:
--   The Tube construction uses the chart image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/KapMulLast.lean#L406-L440
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/KapMulLast.lean#L406-L440

import Mathlib
import Definitions.hex_20.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlkExt
import Definitions.hex_f1.hex_29.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MatGroupHaarUniqueFiniteCompactOpenPos
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_KapMulLast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.Tube
variable {k : ℕ} {η : ℝ}

theorem GlobalTheory.Tube.chart_image (hη : η = 1 ∨ η = -1)
    (hexp : ∀ X : lieE (UH (1 : Matrix (Fin k) (Fin k) ℂ)),
      NormedSpace.exp (unrealify (X : EuclideanSpace ℝ _)) ∈ UH (1 : Matrix (Fin k) (Fin k) ℂ))
    {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) :
    (fun x : Par k => (Matrix.of.symm (chart η x) : PI.MtM (k + 1))) '' Metric.ball 0 ρ =
      (fun g => Matrix.of.symm (top η (Matrix.of g))) ⁻¹' expSet (UH (1 : Matrix (Fin k) (Fin k) ℂ)) (Metric.ball 0 ρ) ∩
        ((fun g => ph (Matrix.of g)) ⁻¹' ((fun θ : ℝ => Complex.exp (θ * Complex.I)) '' Metric.ball 0 ρ) ∩
          tubeO k η (ρ ^ 2 / 2)) := by sorry
