-- Prove2me | Theorems.hex_27.hex_58.Thm_GlobalTheory_KLC_exists_absoluteValue_completeSpace_of_isDiscreteValuationRing
-- name    : GlobalTheory.KLC.exists_absoluteValue_completeSpace_of_isDiscreteValuationRing
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:00:48.859224+00:00
-- url     : https://prove2.me/theorems/27585e97-6863-43b1-830c-fc69616120d6
-- title:
--   KLC: exists absolute Value complete Space of is Discrete Valuation Ring
-- statement:
--   The KLC construction uses the exists absolute Value complete Space of is Discrete Valuation Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsAbsoluteValueCompleteSpaceOfDvr.lean#L73-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsAbsoluteValueCompleteSpaceOfDvr.lean#L73-L104

import Mathlib
import Definitions.hex_b1.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAbsoluteValueCompleteSpaceOfDvr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal TensorProduct
open GlobalTheory GlobalTheory.KLC
open IsDedekindDomain

theorem GlobalTheory.KLC.exists_absoluteValue_completeSpace_of_isDiscreteValuationRing :
    ∀ (R K : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
      [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [Field K] [Algebra R K]
      [IsFractionRing R K], ∃ f : AbsoluteValue K ℝ, IsNonarchimedean f ∧ f.IsNontrivial ∧
      (∀ x : K, f x ≤ 1 ↔ x ∈ Set.range (algebraMap R K)) ∧ CompleteSpace (WithAbs f) := by sorry
