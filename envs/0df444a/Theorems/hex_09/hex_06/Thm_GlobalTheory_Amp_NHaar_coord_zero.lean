-- Prove2me | Theorems.hex_09.hex_06.Thm_GlobalTheory_Amp_NHaar_coord_zero
-- name    : GlobalTheory.Amp.NHaar.coord_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:16:50.604331+00:00
-- url     : https://prove2.me/theorems/09064b80-3bbc-5667-891e-474e038f4cd0
-- title:
--   NHaar: coord zero
-- statement:
--   The NHaar construction uses the coord zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FlagUnipotentLebesgueMeasureIsHaarOn.lean#L136-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FlagUnipotentLebesgueMeasureIsHaarOn.lean#L136-L137

import Mathlib
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_c3.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentLeviRadicalCoordsHomeomorphStatement
import Definitions.hex_02.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagUnipotentLebesgueMeasureIsHaarOn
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
noncomputable section
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.NHaar

theorem GlobalTheory.Amp.NHaar.coord_zero (k r : ℕ) (q : PPar k r) : coord k r (0, q) = pOf k r q := by sorry
