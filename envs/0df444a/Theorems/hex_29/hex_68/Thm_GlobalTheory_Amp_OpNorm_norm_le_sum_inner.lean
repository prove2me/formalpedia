-- Prove2me | Theorems.hex_29.hex_68.Thm_GlobalTheory_Amp_OpNorm_norm_le_sum_inner
-- name    : GlobalTheory.Amp.OpNorm.norm_le_sum_inner
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:17:28.069132+00:00
-- url     : https://prove2.me/theorems/296825e7-9fde-523c-ba17-a11608c1a1b1
-- title:
--   Op Norm: norm le sum inner
-- statement:
--   The Op Norm construction uses the norm le sum inner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IntegrableAndNormAmplitudeLeOfPairings.lean#L9-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IntegrableAndNormAmplitudeLeOfPairings.lean#L9-L15

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_1d.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegrableAndNormAmplitudeLeOfPairings
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.OpNorm

theorem GlobalTheory.Amp.OpNorm.norm_le_sum_inner {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {ι : Type} [Fintype ι]
    (b : OrthonormalBasis ι ℂ W) (u : W) : ‖u‖ ≤ ∑ i, ‖⟪b i, u⟫_ℂ‖ := by sorry
