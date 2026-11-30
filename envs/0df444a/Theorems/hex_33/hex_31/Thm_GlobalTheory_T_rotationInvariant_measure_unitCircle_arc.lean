-- Prove2me | Theorems.hex_33.hex_31.Thm_GlobalTheory_T_rotationInvariant_measure_unitCircle_arc
-- name    : GlobalTheory.T.rotationInvariant_measure_unitCircle_arc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:49:13.65633+00:00
-- url     : https://prove2.me/theorems/33314258-7fc7-55e1-b780-94079c39dcf8
-- title:
--   T: rotation Invariant measure unit Circle arc
-- statement:
--   The T construction uses the rotation Invariant measure unit Circle arc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RotationInvariantMeasureUnitCircleArcStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RotationInvariantMeasureUnitCircleArcStatement.lean#L7-L8

import Mathlib
import Definitions.hex_d3.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RotationInvariantMeasureUnitCircleArc
import Definitions.hex_20.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlkExt
import Definitions.hex_7b.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RotationInvariantMeasureUnitCircleArcStatement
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

theorem GlobalTheory.T.rotationInvariant_measure_unitCircle_arc : ∀ (τ : Measure ℂ) (ρ : ℝ), τ Set.univ < ⊤ → τ {z | ‖z‖ ≠ 1} = 0 → (∀ u : ℂ, ‖u‖ = 1 → τ.map (fun z => u * z) = τ) → 0 < ρ → ρ ≤ Real.pi → τ ((fun θ : ℝ => Complex.exp (θ * Complex.I)) '' Metric.ball 0 ρ) = τ Set.univ * ENNReal.ofReal (ρ / Real.pi) := by sorry
