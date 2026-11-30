-- Prove2me | Theorems.hex_02.hex_af.Thm_GlobalTheory_SgInf_SobTranslate_list_sum_ofReal
-- name    : GlobalTheory.SgInf.SobTranslate.list_sum_ofReal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:59:33.653204+00:00
-- url     : https://prove2.me/theorems/02afcfb9-a02c-5008-b83b-82bdb3f75ae3
-- title:
--   Sob Translate: list sum of Real
-- statement:
--   The Sob Translate construction uses the list sum of Real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SobolevIneqTranslateCompact.lean#L107-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SobolevIneqTranslateCompact.lean#L107-L117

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

theorem GlobalTheory.SgInf.SobTranslate.list_sum_ofReal {α : Type*} (l : List α) (u : α → ℝ) (v : α → ENNReal) (hu : ∀ a, 0 ≤ u a)
    (h : ∀ a ∈ l, ENNReal.ofReal (u a) ≤ v a) :
    0 ≤ (l.map u).sum ∧ ENNReal.ofReal (l.map u).sum ≤ (l.map v).sum := by sorry
