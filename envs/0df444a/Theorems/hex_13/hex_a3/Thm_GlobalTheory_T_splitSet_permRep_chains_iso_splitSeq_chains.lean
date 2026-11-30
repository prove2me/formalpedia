-- Prove2me | Theorems.hex_13.hex_a3.Thm_GlobalTheory_T_splitSet_permRep_chains_iso_splitSeq_chains
-- name    : GlobalTheory.T.splitSet_permRep_chains_iso_splitSeq_chains
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:44:54.277158+00:00
-- url     : https://prove2.me/theorems/13a348f4-6f9d-47f1-8677-ea0447af4886
-- title:
--   T: split Set perm Rep chains iso split Seq chains
-- statement:
--   The T construction uses the split Set perm Rep chains iso split Seq chains property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/SplitSetPermRepChainsIsoSplitSeqChains.lean#L56-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/SplitSetPermRepChainsIsoSplitSeqChains.lean#L56-L58

import Mathlib
import Definitions.hex_7b.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_MemSplitSeqIff
import Definitions.hex_75.hex_9d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_KAcyclicHomology
import Definitions.hex_01.hex_d6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_SplitSetPermRepChainsIsoSplitSeqChains
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits GlobalTheory.HomStab GlobalTheory.SeqCx UpperTheory.V.KL
open CategoryTheory CategoryTheory.Limits GlobalTheory.HomStab GlobalTheory.SeqCx UpperTheory.V.KL

theorem GlobalTheory.T.splitSet_permRep_chains_iso_splitSeq_chains : ∀ (R : Type) [CommRing R] (n p : ℕ), Function.Injective (Finsupp.lmapDomain ℤ ℤ (Subtype.val : SplitSet R n p → _)) ∧ LinearMap.range (Finsupp.lmapDomain ℤ ℤ (Subtype.val : SplitSet R n p → _)) = chains (splitSeq R n) p ∧ ∀ c : SplitSet R n (p + 1) →₀ ℤ, Finsupp.mapDomain (Subtype.val : SplitSet R n p → _) ((splitD R n p).hom c) = bd _ (Finsupp.mapDomain (Subtype.val : SplitSet R n (p + 1) → _) c) := by sorry
