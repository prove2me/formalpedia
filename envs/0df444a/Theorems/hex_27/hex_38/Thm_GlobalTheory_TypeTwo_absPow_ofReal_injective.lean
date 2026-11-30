-- Prove2me | Theorems.hex_27.hex_38.Thm_GlobalTheory_TypeTwo_absPow_ofReal_injective
-- name    : GlobalTheory.TypeTwo.absPow_ofReal_injective
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:10:39.830732+00:00
-- url     : https://prove2.me/theorems/273809a1-84bd-5b04-9e92-5a9a559d129e
-- title:
--   Type Two: abs Pow of Real injective
-- statement:
--   The Type Two construction uses the abs Pow of Real injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsPowOfRealInjective.lean#L10-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsPowOfRealInjective.lean#L10-L22

import Definitions.hex_bb.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OneSubOfIsIrreducible
import Definitions.hex_16.hex_da.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilTensorLiftConclusion
import Definitions.hex_fb.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormalizedAbsCharacterization
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_f8.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsPowOfRealInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.TypeTwo
open scoped TensorProduct
open GlobalTheory GlobalTheory.TypeTwo

theorem GlobalTheory.TypeTwo.absPow_ofReal_injective : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (x y : ℝ), absPow k (x : ℂ) = absPow k (y : ℂ) → x = y := by sorry
