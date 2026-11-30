-- Prove2me | Theorems.hex_18.hex_0d.Thm_GlobalTheory_AdicSpan_rat_mem_adicInt_iff
-- name    : GlobalTheory.AdicSpan.rat_mem_adicInt_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:17:10.249127+00:00
-- url     : https://prove2.me/theorems/180d4341-dafb-5ed4-8b45-bfe5a0a912da
-- title:
--   Adic Span: rat mem adic Int iff
-- statement:
--   The Adic Span construction uses the rat mem adic Int iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdicIntegralTensorBasisIffExistsIntegralMultiple.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdicIntegralTensorBasisIffExistsIntegralMultiple.lean#L12-L17

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_d3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntBTmulBasis
import Definitions.hex_c0.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyAdicIntegralSpanClosedMulStar
import Definitions.hex_32.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdicIntegralTensorBasisIffExistsIntegralMultiple
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.AdicSpan
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.AdicSpan

theorem GlobalTheory.AdicSpan.rat_mem_adicInt_iff (v : HeightOneSpectrum ℤ) (q : ℚ) :
    algebraMap ℚ (v.adicCompletion ℚ) q ∈ v.adicCompletionIntegers ℚ ↔ v.valuation ℚ q ≤ 1 := by sorry
