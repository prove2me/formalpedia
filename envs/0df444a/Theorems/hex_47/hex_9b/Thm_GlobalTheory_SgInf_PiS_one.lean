-- Prove2me | Theorems.hex_47.hex_9b.Thm_GlobalTheory_SgInf_PiS_one
-- name    : GlobalTheory.SgInf.PiS_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:52:31.756803+00:00
-- url     : https://prove2.me/theorems/479bc760-2207-5fcf-942c-6ce0e25eb9c5
-- title:
--   Sg Inf: Pi S one
-- statement:
--   The Sg Inf construction uses the Pi S one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/MatrixOfBesselTwoSidedAction.lean#L174-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/MatrixOfBesselTwoSidedAction.lean#L174-L175

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SgInf
variable {k r : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {Wp : Type*} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
variable {Wq : Type*} [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq]

theorem GlobalTheory.SgInf.PiS_one (ψ : Mat k r → ℂ) (π : Mat k r → (Wp →L[ℂ] Wp)) : PiS ψ π 1 = ψ 1 • π 1 := by sorry
