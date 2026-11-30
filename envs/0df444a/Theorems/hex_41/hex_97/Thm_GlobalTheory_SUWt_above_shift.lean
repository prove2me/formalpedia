-- Prove2me | Theorems.hex_41.hex_97.Thm_GlobalTheory_SUWt_above_shift
-- name    : GlobalTheory.SUWt.above_shift
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:44:00.878911+00:00
-- url     : https://prove2.me/theorems/4197248d-afb1-5ec7-ba49-dc01784db3fc
-- title:
--   SUWt: above shift
-- statement:
--   The SUWt construction uses the above shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/WeightsOfExtension.lean#L193-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/WeightsOfExtension.lean#L193-L201

import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_21.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeightsOfExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.SUWt
variable {n : ℕ}

theorem GlobalTheory.SUWt.above_shift (P : Fin n → Fin n → Prop) (μ Λ : Fin n → ℝ) (d : ℝ) :
    Above P (fun a => μ a - d) (fun a => Λ a - d) ↔ Above P μ Λ := by sorry
