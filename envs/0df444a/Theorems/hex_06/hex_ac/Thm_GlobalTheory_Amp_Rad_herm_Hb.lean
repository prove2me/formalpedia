-- Prove2me | Theorems.hex_06.hex_ac.Thm_GlobalTheory_Amp_Rad_herm_Hb
-- name    : GlobalTheory.Amp.Rad.herm_Hb
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:52:55.039473+00:00
-- url     : https://prove2.me/theorems/06ac7767-c46a-5391-a446-0cad41c2df8e
-- title:
--   Rad: herm Hb
-- statement:
--   The Rad construction uses the herm Hb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsotropicStabilizerRadicalStructure.lean#L65-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsotropicStabilizerRadicalStructure.lean#L65-L66

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.Rad
variable {k r : ℕ}

theorem GlobalTheory.Amp.Rad.herm_Hb (v w : Fin (k + 1) → ℂ) : herm (Hb k) v w = ∑ j, star (w j) * (sg k j * v j) := by sorry
