-- Prove2me | Theorems.hex_45.hex_01.Thm_GlobalTheory_Amp_Rad_skewM_unique
-- name    : GlobalTheory.Amp.Rad.skewM_unique
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T05:06:12.458779+00:00
-- url     : https://prove2.me/theorems/4501dc62-d627-42bc-b53b-f8a655314b77
-- title:
--   Rad: skew M unique
-- statement:
--   The Rad construction uses the skew M unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsotropicStabilizerRadicalStructure.lean#L295-L312
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsotropicStabilizerRadicalStructure.lean#L295-L312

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

theorem GlobalTheory.Amp.Rad.skewM_unique (S : Matrix (Fin r) (Fin r) ℂ) (hS : Sᴴ = -S) :
    ∃! p : (UT r → ℂ) × (Fin r → ℝ), S = skewM p.1 p.2 := by sorry
