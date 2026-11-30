-- Prove2me | Theorems.hex_3e.hex_c2.Thm_GlobalTheory_T_self_dual_measure_real_diagonal
-- name    : GlobalTheory.T.self_dual_measure_real_diagonal
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:31:28.521895+00:00
-- url     : https://prove2.me/theorems/3ec284e7-39b7-516c-b981-dcb1c097b83a
-- title:
--   T: self dual measure real diagonal
-- statement:
--   The T construction uses the self dual measure real diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SelfDualMeasureRealDiagonalStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SelfDualMeasureRealDiagonalStatement.lean#L8-L9

import Mathlib
import Definitions.hex_07.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SelfDualMeasureRealDiagonal
import Definitions.hex_26.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GaugeUnfold
import Definitions.hex_15.hex_77.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_Statement
import Definitions.hex_25.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SelfDualMeasureRealDiagonalStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.self_dual_measure_real_diagonal : ∀ (κ : Type) [Fintype κ] (d : κ → ℝ), (∀ k, d k ≠ 0) → ∀ μ : Measure (κ → ℝ), SelfDual μ (fun x y => Complex.exp (2 * Real.pi * Complex.I * ((∑ k, d k * (x k * y k) : ℝ) : ℂ))) → μ = ENNReal.ofReal (∏ k, √|d k|) • (volume : Measure (κ → ℝ)) := by sorry
