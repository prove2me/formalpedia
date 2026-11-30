-- Prove2me | Theorems.hex_17.hex_10.Thm_GlobalTheory_SgInf_SobTranslate_ofReal_integral_le
-- name    : GlobalTheory.SgInf.SobTranslate.ofReal_integral_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:59:35.148483+00:00
-- url     : https://prove2.me/theorems/1710ccb8-47c9-5375-ae20-ec5fc7c783f5
-- title:
--   Sob Translate: of Real integral le
-- statement:
--   The Sob Translate construction uses the of Real integral le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SobolevIneqTranslateCompact.lean#L99-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SobolevIneqTranslateCompact.lean#L99-L105

import Mathlib
import Definitions.hex_22.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarCompactLtTop
import Definitions.hex_b8.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SobolevIneqTranslateCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.SobTranslate
variable {k r : ℕ}

theorem GlobalTheory.SgInf.SobTranslate.ofReal_integral_le {α : Type*} [MeasurableSpace α] (ν : Measure α) (g : α → ℝ)
    (hg : ∀ y, 0 ≤ g y) : ENNReal.ofReal (∫ y, g y ∂ν) ≤ ∫⁻ y, ENNReal.ofReal (g y) ∂ν := by sorry
