-- Prove2me | solution 1 for GlobalTheory.T.kaehler_rank_transcendence_degree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:41:23.816934+00:00
-- url     : https://prove2.me/submissions/e697cab8-0114-4cd0-8c90-3688247cb905

import Mathlib
import Definitions.hex_8c.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_KaehlerRankTranscendenceDegree
import Mathlib
import Definitions.hex_bc.hex_90.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_KaehlerRankTranscendenceDegreeStatement
import Theorems.hex_e9.hex_b2.Thm_GlobalTheory_CompanionTheory_Kaehler_finrank_kaehlerDifferential_of_adjoin_eq_top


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
theorem _root_.solution : ∀ (K L : Type) [Field K] [Field L] [Algebra K L] (I : Type) [Fintype I] (u : I → L),
    AlgebraicIndependent K u → IntermediateField.adjoin K (Set.range u) = ⊤ →
    Module.finrank L (KaehlerDifferential K L) = Fintype.card I := by
  first | exact @GlobalTheory.CompanionTheory.Kaehler.finrank_kaehlerDifferential_of_adjoin_eq_top | exact GlobalTheory.CompanionTheory.Kaehler.finrank_kaehlerDifferential_of_adjoin_eq_top | (intros; apply GlobalTheory.CompanionTheory.Kaehler.finrank_kaehlerDifferential_of_adjoin_eq_top <;> assumption)
end _root_.GlobalTheory.T
