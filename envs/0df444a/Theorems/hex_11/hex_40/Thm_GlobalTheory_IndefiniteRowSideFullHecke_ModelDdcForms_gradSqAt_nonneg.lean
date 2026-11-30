-- Prove2me | Theorems.hex_11.hex_40.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ModelDdcForms_gradSqAt_nonneg
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms.gradSqAt_nonneg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:51:04.129791+00:00
-- url     : https://prove2.me/theorems/1140c728-6fef-47c8-9883-84a68c6e74bf
-- title:
--   Model Ddc Forms: grad Sq At nonneg
-- statement:
--   The Model Ddc Forms construction uses the grad Sq At nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/ModelDdcForms.lean#L116-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/ModelDdcForms.lean#L116-L121

import Mathlib
import Definitions.hex_be.hex_1c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialOfFun
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M MeasureTheory

theorem GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms.gradSqAt_nonneg {e : ℕ} {X : Type} [TopologicalSpace X]
    (ψ : OpenPartialHomeomorph X (Fin e → ℂ)) (f : X → ℝ) (z w : Fin e → ℂ) :
    0 ≤ gradSqAt ψ f z w := by sorry
