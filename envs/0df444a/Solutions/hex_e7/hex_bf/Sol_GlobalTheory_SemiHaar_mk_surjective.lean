-- Prove2me | solution 1 for GlobalTheory.SemiHaar.mk_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T20:54:01.816751+00:00
-- url     : https://prove2.me/submissions/c8f9f46a-7659-443c-9d34-dada042122cf

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_eb.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SemiMeasIsMulLeftInvariant
import Definitions.hex_ac.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SemiMeasFiniteOnCompactsAndOpenPos
import Definitions.hex_9e.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EqSemiMeasOfCovolOne
import Theorems.hex_80.hex_03.Thm_GlobalTheory_MixPer_exists_mul_of_mem_sup_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Function GlobalTheory.MixPer
open scoped Pointwise NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.SemiHaar
variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H] (N : Subgroup G) (s : H →* G)
  (hnorm : ∀ n ∈ N, ∀ h, s h * n * (s h)⁻¹ ∈ N)
include hnorm
omit [TopologicalSpace G] [IsTopologicalGroup G]
namespace GlobalTheory.SemiHaar
theorem _root_.solution : Surjective (mk N s) := fun g => by
  obtain ⟨n, hn, h, hg⟩ := exists_mul_of_mem_sup_range N s hnorm g.2
  exact ⟨(h, ⟨n, hn⟩), Subtype.ext hg.symm⟩
end GlobalTheory.SemiHaar
