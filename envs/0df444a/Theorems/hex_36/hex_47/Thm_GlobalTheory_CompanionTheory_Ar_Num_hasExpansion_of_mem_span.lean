-- Prove2me | Theorems.hex_36.hex_47.Thm_GlobalTheory_CompanionTheory_Ar_Num_hasExpansion_of_mem_span
-- name    : GlobalTheory.CompanionTheory.Ar.Num.hasExpansion_of_mem_span
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:47:02.767656+00:00
-- url     : https://prove2.me/theorems/36474d7b-5c80-5532-99c4-1347ec2e3f33
-- title:
--   Num: has Expansion of mem span
-- statement:
--   The Num construction uses the has Expansion of mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/HasExpansionOfMemSpan.lean#L66-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/HasExpansionOfMemSpan.lean#L66-L86

import Mathlib
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_55.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyBundles
import Definitions.hex_46.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_HasExpansionOfMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num
noncomputable section

theorem GlobalTheory.CompanionTheory.Ar.Num.hasExpansion_of_mem_span {N k : ℕ} (hk : 1 ≤ k) {G : MvPolynomial (Fin N) ℤ}
    (hG : G ∈ Submodule.span ℤ (Set.range fun μ : k.Partition => hsymmPart (Fin N) ℤ μ)) :
    HasExpansion N k G := by sorry
