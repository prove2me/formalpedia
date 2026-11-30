-- Prove2me | solution 1 for GlobalTheory.T.eq_zero_of_mem_aug_of_isEig_of_not_intertwine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:34:00.601197+00:00
-- url     : https://prove2.me/submissions/b70b72a6-f069-4604-9e98-9bbcd2f35295

import Mathlib
import Definitions.hex_fa.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EigEqZeroOfMemAugOfNotIntertwine
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_9c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EigEqZeroOfMemAugOfNotIntertwineStatement
import Theorems.hex_3a.hex_ea.Thm_GlobalTheory_PsType_eig_eq_zero_of_mem_aug_of_not_intertwine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PsType
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (G V : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V), IsSmooth π → ∀ (J N : Set G) (θ : G → ℂ), Datum J θ → Datum N (fun _ => 1) → (∀ y ∈ N, (y ∈ J ∧ θ y = 1) ∨ ∃ j ∈ J, y * j * y⁻¹ ∈ J ∧ θ j ≠ θ (y * j * y⁻¹)) → ∀ u ∈ aug π N (fun _ => 1), IsEig π J θ u → u = 0 := by
  first | exact @GlobalTheory.PsType.eig_eq_zero_of_mem_aug_of_not_intertwine | exact GlobalTheory.PsType.eig_eq_zero_of_mem_aug_of_not_intertwine | (intros; apply GlobalTheory.PsType.eig_eq_zero_of_mem_aug_of_not_intertwine <;> assumption)
end _root_.GlobalTheory.T
