-- Prove2me | solution 1 for GlobalTheory.PsType.aug_mono_set
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:25:59.341318+00:00
-- url     : https://prove2.me/submissions/ebfaebae-f382-4ec9-a685-c803f8a6e312

import Mathlib
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_af.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CharacterEigenspaceIsComplPrincipalSeriesTwistedStatement
import Definitions.hex_9c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EigEqZeroOfMemAugOfNotIntertwineStatement
import Definitions.hex_d9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsEigTranslateOfSubMemAugStatement
import Definitions.hex_ca.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EigenvectorEqZeroOfMemTwistedSpanChain

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PsType
open GlobalTheory GlobalTheory.PsType
namespace GlobalTheory.PsType
theorem _root_.solution {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V)
    {A B : Set G} (θ : G → ℂ) (h : A ⊆ B) : aug π A θ ≤ aug π B θ := by
  unfold aug
  refine Submodule.span_mono ?_
  rintro x ⟨y, hy, w, rfl⟩
  exact ⟨y, h hy, w, rfl⟩
end GlobalTheory.PsType
