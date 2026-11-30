-- Prove2me | Theorems.hex_13.hex_ff.Thm_GlobalTheory_CompanionTheory_Ar_OrthSum_normDegree_rank_iSup
-- name    : GlobalTheory.CompanionTheory.Ar.OrthSum.normDegree_rank_iSup
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:59:35.028678+00:00
-- url     : https://prove2.me/theorems/13ff8852-8a39-4563-a62d-e133f3d51d3b
-- title:
--   Orth Sum: norm Degree rank i Sup
-- statement:
--   The Orth Sum construction uses the norm Degree rank i Sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/NormalizedDegreeOrthogonalSum.lean#L144-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/NormalizedDegreeOrthogonalSum.lean#L144-L151

import Mathlib
import Definitions.hex_6d.hex_51.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsOrthFull
import Definitions.hex_00.hex_eb.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_SpanLeOfMem
import Definitions.hex_6e.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_NormalizedDegreeOrthogonalSum
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.Heights₂.Heights NumberField TensorProduct ComplexAt GlobalTheory.CompanionTheory.Ar Matrix
open scoped BigOperators ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.OrthSum
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.CompanionTheory.Ar.OrthSum.normDegree_rank_iSup : ∀ (K : Type) [Field K] [NumberField K] (E : HermitianBundle.{0} K) (I : Type) [Fintype I] (F : I → Submodule (𝓞 K) E.carrier), (∀ a b, a ≠ b → OrthAt E (F a) (F b)) → E.normDegree (⨆ a, F a) = ∑ a, E.normDegree (F a) ∧ E.rank (⨆ a, F a) = ∑ a, E.rank (F a) := by sorry
