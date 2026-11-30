-- Prove2me | Theorems.hex_43.hex_5b.Thm_GlobalTheory_EigenSplit_baseChangeAction_toModuleEnd_apply
-- name    : GlobalTheory.EigenSplit.baseChangeAction_toModuleEnd_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:25:35.336762+00:00
-- url     : https://prove2.me/theorems/435bb1b1-06a5-5335-bca9-993eaa12662f
-- title:
--   Eigen Split: base Change Action to Module End apply
-- statement:
--   The Eigen Split construction uses the base Change Action to Module End apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinrankEigenspaceEmbeddingOne.lean#L13-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinrankEigenspaceEmbeddingOne.lean#L13-L19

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
variable {E : Type} [Field E] [NumberField E] {K : Type} [CommRing K]

theorem GlobalTheory.EigenSplit.baseChangeAction_toModuleEnd_apply (a : 𝓞 E) (x : K ⊗[ℤ] 𝓞 E) :
    baseChangeAction K (Module.toModuleEnd ℤ (𝓞 E) : 𝓞 E →+* Module.End ℤ (𝓞 E)) a x
      = (1 ⊗ₜ a) * x := by sorry
