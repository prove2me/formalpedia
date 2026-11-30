-- Prove2me | Theorems.hex_01.hex_97.Thm_GlobalTheory_SUSplit_det_Jm_ne_zero
-- name    : GlobalTheory.SUSplit.det_Jm_ne_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:43:58.752128+00:00
-- url     : https://prove2.me/theorems/01974e0c-cb58-523b-ba9c-5fec064d6ac4
-- title:
--   SUSplit: det Jm ne zero
-- statement:
--   The SUSplit construction uses the det Jm ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryToSpecialUnitaryLocal.lean#L11-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryToSpecialUnitaryLocal.lean#L11-L16

import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_c7.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryToSpecialUnitaryLocal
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
open GlobalTheory GlobalTheory.SUSplit
variable {n : ℕ}

theorem GlobalTheory.SUSplit.det_Jm_ne_zero (ε : Fin n → Bool) : (Jm ε).det ≠ 0 := by sorry
