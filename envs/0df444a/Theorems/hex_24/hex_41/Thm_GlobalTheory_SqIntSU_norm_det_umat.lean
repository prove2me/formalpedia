-- Prove2me | Theorems.hex_24.hex_41.Thm_GlobalTheory_SqIntSU_norm_det_umat
-- name    : GlobalTheory.SqIntSU.norm_det_umat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:18:40.291552+00:00
-- url     : https://prove2.me/theorems/24412f56-1c9b-5b79-a726-d751565fa65a
-- title:
--   Sq Int SU: norm det umat
-- statement:
--   The Sq Int SU construction uses the norm det umat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SquareIntegrableIffExtension.lean#L106-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SquareIntegrableIffExtension.lean#L106-L122

import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_77.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SquareIntegrableIffExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.SqIntSU
variable {n : ℕ}
attribute [local instance] circleBorelMS
attribute [local instance] circleBorelSpace
variable (ε : Fin n → Bool)
attribute [local instance] locallyCompact_special
attribute [local instance] secondCountable_special
attribute [local instance] sigmaCompact_special

theorem GlobalTheory.SqIntSU.norm_det_umat (g : UJ ε) : ‖(umat g).det‖ = 1 := by sorry
