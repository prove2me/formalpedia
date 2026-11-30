-- Prove2me | Theorems.hex_03.hex_4e.Thm_GlobalTheory_Amp_SecBound_isUnit_det_diag
-- name    : GlobalTheory.Amp.SecBound.isUnit_det_diag
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:43:32.812203+00:00
-- url     : https://prove2.me/theorems/034e7b57-5790-57d8-8582-eb674ecd9eb6
-- title:
--   Sec Bound: is Unit det diag
-- statement:
--   The Sec Bound construction uses the is Unit det diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SiegelHeightBoundSection.lean#L287-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SiegelHeightBoundSection.lean#L287-L290

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_ff.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MovedDualVectorPairingBoundedMajorantStatement
import Definitions.hex_2e.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MajorantFlagLengthsInvarianceTorusPositivity
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_dd.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelHeightBoundSection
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
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.SecBound
variable {k r : ℕ}

theorem GlobalTheory.Amp.SecBound.isUnit_det_diag {a : Fin r → ℝ} (ha : ∀ b, 0 < a b) :
    IsUnit (Matrix.diagonal fun b => (a b : ℂ)).det := by sorry
