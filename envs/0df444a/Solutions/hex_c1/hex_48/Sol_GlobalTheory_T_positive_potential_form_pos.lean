-- Prove2me | solution 1 for GlobalTheory.T.positive_potential_form_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:24:27.127622+00:00
-- url     : https://prove2.me/submissions/fbe5a4c8-93b8-489f-9bfc-15ca124d25bf

import Mathlib
import Definitions.hex_e5.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PositivePotentialFormPos
import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_50.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PositivePotentialFormPosStatement
import Theorems.hex_0e.hex_19.Thm_GlobalTheory_formAt_pos_of_isPosPot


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
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X) (P : LocPot X) (ψ : OpenPartialHomeomorph X (Fin e → ℂ)), IsPotential A P → IsPosPot A P → IsCompatChart A ψ → ∀ z ∈ ψ.target, ∀ w : Fin e → ℂ, w ≠ 0 → 0 < formAt ψ P z w := by
  first | exact @GlobalTheory.formAt_pos_of_isPosPot | exact GlobalTheory.formAt_pos_of_isPosPot | (intros; apply GlobalTheory.formAt_pos_of_isPosPot <;> assumption)
end _root_.GlobalTheory.T
