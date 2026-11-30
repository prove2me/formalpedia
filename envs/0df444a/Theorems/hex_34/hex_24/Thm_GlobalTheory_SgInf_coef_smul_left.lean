-- Prove2me | Theorems.hex_34.hex_24.Thm_GlobalTheory_SgInf_coef_smul_left
-- name    : GlobalTheory.SgInf.coef_smul_left
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T04:00:10.499502+00:00
-- url     : https://prove2.me/theorems/34247f81-b1af-4a2f-ae95-dd8f29f96b60
-- title:
--   Sg Inf: coef smul left
-- statement:
--   The Sg Inf construction uses the coef smul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/MatrixOfBesselTwoSidedAction.lean#L177-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/MatrixOfBesselTwoSidedAction.lean#L177-L179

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

theorem GlobalTheory.SgInf.coef_smul_left (σ : Mat k r → (H →L[ℂ] H)) (c : ℂ) (u v : H) (g : Mat k r) :
    coef σ (c • u) v g = c * coef σ u v g := by sorry
