-- Prove2me | solution 1 for GlobalTheory.T.qExpansion_polyGrowth_summable_continuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:32:32.270215+00:00
-- url     : https://prove2.me/submissions/4027b31b-572d-4f09-827a-74c01ae285a9

import Mathlib
import Definitions.hex_9f.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QExpansionPolyGrowthSummableContinuous
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_0a.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QExpansionPolyGrowthSummableContinuousStatement
import Theorems.hex_97.hex_9d.Thm_GlobalTheory_EisM_qs_summable_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ a : ℕ → ℂ, PolyB a → (∀ τ : ℍ, Summable fun n : ℕ => ‖a n * cexp (2 * π * Complex.I * n * τ)‖) ∧ Continuous (qs a) := by
  first | exact @GlobalTheory.EisM.qs_summable_continuous | exact GlobalTheory.EisM.qs_summable_continuous | (intros; apply GlobalTheory.EisM.qs_summable_continuous <;> assumption)
end _root_.GlobalTheory.T
