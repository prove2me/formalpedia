-- Prove2me | solution 1 for GlobalTheory.T.compact_dvr_adic_complete_separated_uniformizer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:48:08.469596+00:00
-- url     : https://prove2.me/submissions/04b90399-3e7d-4afc-8728-b6d07edbb9ce

import Mathlib
import Definitions.hex_9b.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompactDvrAdicCompleteSeparatedUniformizer
import Mathlib
import Definitions.hex_ad.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompactDvrAdicCompleteSeparatedUniformizerStatement
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_compact_dvr_complete_separated


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [TopologicalSpace O] [IsTopologicalRing O] [CompactSpace O] [T2Space O], IsAdic (IsLocalRing.maximalIdeal O) → ∀ (ϖ : O), Irreducible ϖ → (∀ x : ℕ → O, ∃ a : O, ∀ n : ℕ, ∃ b : O, a - ∑ j ∈ Finset.range n, ϖ ^ j * x j = ϖ ^ n * b) ∧ (∀ a : O, (∀ n : ℕ, ∃ b : O, a = ϖ ^ n * b) → a = 0) := by
  first | exact @GlobalTheory.compact_dvr_complete_separated | exact GlobalTheory.compact_dvr_complete_separated | (intros; apply GlobalTheory.compact_dvr_complete_separated <;> assumption)
end _root_.GlobalTheory.T
