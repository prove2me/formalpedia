-- Prove2me | Theorems.hex_04.hex_02.Thm_GlobalTheory_T_exists_productChart_tangentEquiv_ballVolume
-- name    : GlobalTheory.T.exists_productChart_tangentEquiv_ballVolume
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:18:34.90027+00:00
-- url     : https://prove2.me/theorems/040207ab-a53d-56ae-9474-230c78a85c33
-- title:
--   T: exists product Chart tangent Equiv ball Volume
-- statement:
--   The T construction uses the exists product Chart tangent Equiv ball Volume property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsProductChartTangentEquivBallVolumeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsProductChartTangentEquivBallVolumeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_47.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsProductChartTangentEquivBallVolume
import Definitions.hex_20.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlkExt
import Definitions.hex_e2.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsProductChartTangentEquivBallVolumeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.Tube
open scoped InnerProductSpace ENNReal ComplexConjugate
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_productChart_tangentEquiv_ballVolume : ∀ (k : ℕ) (η : ℝ), 1 ≤ k → (η = 1 ∨ η = -1) → ∃ L : Par k ≃L[ℝ] lieE (UH (Hd k η)), (∀ v : Par k, unrealify ((L v : lieE (UH (Hd k η))) : EuclideanSpace ℝ _) = tang η v) ∧ ∀ ρ : ℝ, 0 < ρ → volume (L '' Metric.ball (0 : Par k) ρ) = volume (Metric.ball (0 : lieE (UH (1 : Matrix (Fin k) (Fin k) ℂ))) ρ) * ENNReal.ofReal (2 * ρ * (Real.pi ^ k * ρ ^ (2 * k) / (k.factorial : ℝ))) := by sorry
