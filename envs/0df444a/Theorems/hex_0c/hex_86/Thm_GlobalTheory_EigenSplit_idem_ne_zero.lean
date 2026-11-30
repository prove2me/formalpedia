-- Prove2me | Theorems.hex_0c.hex_86.Thm_GlobalTheory_EigenSplit_idem_ne_zero
-- name    : GlobalTheory.EigenSplit.idem_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:25:10.073126+00:00
-- url     : https://prove2.me/theorems/0c86cfac-7c8d-500e-8e4f-473105a25afc
-- title:
--   Eigen Split: idem ne zero
-- statement:
--   The Eigen Split construction uses the idem ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinrankEigenspaceEmbeddingOne.lean#L33-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinrankEigenspaceEmbeddingOne.lean#L33-L37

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
variable {ι : Type} [DecidableEq ι] {τ : ι → 𝓞 E →+* K}

theorem GlobalTheory.EigenSplit.idem_ne_zero [Nontrivial K] (h : IsSplitting τ) (i : ι) : idem h i ≠ 0 := by sorry
