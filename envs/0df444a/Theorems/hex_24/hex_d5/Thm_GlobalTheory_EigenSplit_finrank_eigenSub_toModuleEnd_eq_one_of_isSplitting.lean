-- Prove2me | Theorems.hex_24.hex_d5.Thm_GlobalTheory_EigenSplit_finrank_eigenSub_toModuleEnd_eq_one_of_isSplitting
-- name    : GlobalTheory.EigenSplit.finrank_eigenSub_toModuleEnd_eq_one_of_isSplitting
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:25:10.17693+00:00
-- url     : https://prove2.me/theorems/24d5ddd9-a873-5096-9a28-d1034e267bd9
-- title:
--   Eigen Split: finrank eigen Sub to Module End eq one of is Splitting
-- statement:
--   The Eigen Split construction uses the finrank eigen Sub to Module End eq one of is Splitting property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinrankEigenspaceEmbeddingOne.lean#L54-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinrankEigenspaceEmbeddingOne.lean#L54-L68

import Mathlib
import Definitions.hex_a7.hex_22.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsIsComplEigenSubOfValuationRing
import Definitions.hex_5b.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankEigenspaceEmbeddingOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NumberField
open GlobalTheory.EigenSplit
open GlobalTheory
open GlobalTheory.EigenSplit

theorem GlobalTheory.EigenSplit.finrank_eigenSub_toModuleEnd_eq_one_of_isSplitting {E V : Type} [Field E] [NumberField E]
    [CommRing V] [IsDomain V] [ValuationRing V] {ι : Type} [Fintype ι] [DecidableEq ι]
    (σ : ι → 𝓞 E →+* V) (K : Type) [Field K] [Algebra V K] [IsFractionRing V K]
    (h : IsSplitting fun i => (algebraMap V K).comp (σ i)) (i₀ : ι) :
    Module.finrank V (eigenSub (baseChangeAction V
      (Module.toModuleEnd ℤ (𝓞 E) : 𝓞 E →+* Module.End ℤ (𝓞 E))) (σ i₀)) = 1 := by sorry
