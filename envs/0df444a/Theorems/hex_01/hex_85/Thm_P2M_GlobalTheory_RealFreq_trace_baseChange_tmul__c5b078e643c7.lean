-- Prove2me | Theorems.hex_01.hex_85.Thm_P2M_GlobalTheory_RealFreq_trace_baseChange_tmul__c5b078e643c7
-- name    : P2M_GlobalTheory_RealFreq_trace_baseChange_tmul__c5b078e643c7
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:34:45.028493+00:00
-- url     : https://prove2.me/theorems/01852609-a1e8-5a9b-b92c-b1f6a8d5d1b7
-- title:
--   P2 M Global Theory Real Freq trace base Change tmul  c5b078e643c7: P2 M Global Theory Real Freq trace base Change tmul  c5b078e643c7
-- statement:
--   The P2 M Global Theory Real Freq trace base Change tmul  c5b078e643c7 construction uses the P2 M Global Theory Real Freq trace base Change tmul  c5b078e643c7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneThetaEmbeddingExists.lean#L145-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneThetaEmbeddingExists.lean#L145-L150

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_4f.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneThetaEmbeddingExists
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.RealFreq
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open Matrix
omit [NumberField F] [NumberField E]

theorem P2M_GlobalTheory_RealFreq_trace_baseChange_tmul__c5b078e643c7 [FiniteDimensional F E] (R : Type) [CommRing R] [Algebra F R] (a : R) (e : E) :
    Algebra.trace R (R ⊗[F] E) (a ⊗ₜ[F] e) = a * algebraMap F R (Algebra.trace F E e) := by sorry

alias «GlobalTheory».«RealFreq».«trace_baseChange_tmul'» := P2M_GlobalTheory_RealFreq_trace_baseChange_tmul__c5b078e643c7
