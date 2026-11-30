-- Prove2me | solution 1 for GlobalTheory.T.siegel_action_preserves_flat_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:45:30.781129+00:00
-- url     : https://prove2.me/submissions/4122ec82-b612-46e2-9332-7282dbaed88b

import Mathlib
import Definitions.hex_c3.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelActionPreservesFlatForm
import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_2c.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelActionPreservesFlatFormStatement
import Theorems.hex_7b.hex_1f.Thm_GlobalTheory_UnivAction_univAct


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ g : ℕ, ∀ γ : Sp g, Set.BijOn (actU γ) (cov (siegel g) g) (cov (siegel g) g) ∧ DifferentiableOn ℂ (actU γ) (cov (siegel g) g) ∧ (∀ P ∈ cov (siegel g) g, IsUnit (den γ (tauU P.1)) ∧ tauU (actU γ P).1 = moeb γ (tauU P.1) ∧ flat tauU (actU γ P) = flat tauU P ᵥ* (γ⁻¹).mat ∧ pull (actU γ) (om0 tauU) P = om0 tauU P ∧ (P.2 = 0 → (actU γ P).2 = 0)) := by
  first | exact @GlobalTheory.UnivAction.univAct | exact GlobalTheory.UnivAction.univAct | (intros; apply GlobalTheory.UnivAction.univAct <;> assumption)
end _root_.GlobalTheory.T
