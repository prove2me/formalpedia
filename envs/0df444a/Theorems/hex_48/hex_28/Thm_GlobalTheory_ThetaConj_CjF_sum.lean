-- Prove2me | Theorems.hex_48.hex_28.Thm_GlobalTheory_ThetaConj_CjF_sum
-- name    : GlobalTheory.ThetaConj.CjF.sum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:15:08.462105+00:00
-- url     : https://prove2.me/theorems/4828d918-f9b9-5aad-ad9f-1490ecfa2e78
-- title:
--   Cj F: sum
-- statement:
--   The Cj F construction uses the sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsTraceCompatibleTorusEmbeddingStandardTorus.lean#L261-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsTraceCompatibleTorusEmbeddingStandardTorus.lean#L261-L268

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_18.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_PderivIterEqPderivListOfDifferentiableOn
import Definitions.hex_b2.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsTraceCompatibleTorusEmbeddingStandardTorus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.ThetaConj

theorem GlobalTheory.ThetaConj.CjF.sum {D : D7} {N N' : ℕ} {M : IntermediateField ℚ ℂ} {ρ : M →ₐ[ℚ] ℂ} {ι : Type*}
    (s : Finset ι) {F F' : ι → VC D N N' → ℂ} (h : ∀ i ∈ s, CjF D M ρ (F i) (F' i)) :
    CjF D M ρ (fun z => ∑ i ∈ s, F i z) (fun z => ∑ i ∈ s, F' i z) := by sorry
