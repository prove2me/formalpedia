-- Prove2me | Theorems.hex_11.hex_94.Thm_GlobalTheory_T_form_at_continuous
-- name    : GlobalTheory.T.form_at_continuous
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:27:08.562594+00:00
-- url     : https://prove2.me/theorems/1194c902-3a68-513f-8e92-677795eb2558
-- title:
--   T: form at continuous
-- statement:
--   The T construction uses the form at continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormAtContinuousStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormAtContinuousStatement.lean#L9-L10

import Mathlib
import Definitions.hex_3f.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormAtContinuous
import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_2d.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormAtContinuousStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory
open scoped ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.form_at_continuous : ∀ {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X) (P : LocPot X) (ψ : OpenPartialHomeomorph X (Fin e → ℂ)), IsPotential A P → IsCompatChart A ψ → ContinuousOn (fun p : (Fin e → ℂ) × (Fin e → ℂ) => formAt ψ P p.1 p.2) (ψ.target ×ˢ Set.univ) := by sorry
