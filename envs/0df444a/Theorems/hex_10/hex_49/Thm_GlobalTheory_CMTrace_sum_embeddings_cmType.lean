-- Prove2me | Theorems.hex_10.hex_49.Thm_GlobalTheory_CMTrace_sum_embeddings_cmType
-- name    : GlobalTheory.CMTrace.sum_embeddings_cmType
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:01:39.914992+00:00
-- url     : https://prove2.me/theorems/104982bf-0ebe-58e8-a337-840866d036dd
-- title:
--   CMTrace: sum embeddings cm Type
-- statement:
--   The CMTrace construction uses the sum embeddings cm Type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmTraceFormImaginaryPart.lean#L9-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmTraceFormImaginaryPart.lean#L9-L46

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_c0.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PolarisationModuleIndex
import Definitions.hex_03.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmTraceFormImaginaryPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CMVal GlobalTheory.LatJet GlobalTheory.RealMult
open GlobalTheory.IndefiniteRowSideFullHecke.PolarisationModuleIndex (latMod polMod dualLat TrInt bar)
open GlobalTheory GlobalTheory.CMTrace

theorem GlobalTheory.CMTrace.sum_embeddings_cmType {E : Type} [Field E] [NumberField E] [IsCMField E] {I : Type} [Fintype I]
    (φ : I → E →+* ℂ) (hφ : IsCMType φ) (g : (E →+* ℂ) → ℂ) :
    ∑ σ : E →+* ℂ, g σ = ∑ i, (g (φ i) + g (ComplexEmbedding.conjugate (φ i))) := by sorry
