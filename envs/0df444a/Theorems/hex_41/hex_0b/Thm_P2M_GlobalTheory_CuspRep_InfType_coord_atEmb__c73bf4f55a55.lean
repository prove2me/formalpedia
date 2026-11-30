-- Prove2me | Theorems.hex_41.hex_0b.Thm_P2M_GlobalTheory_CuspRep_InfType_coord_atEmb__c73bf4f55a55
-- name    : P2M_GlobalTheory_CuspRep_InfType_coord_atEmb__c73bf4f55a55
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:07:14.364749+00:00
-- url     : https://prove2.me/theorems/410b4c6a-b15f-53dc-a902-4cfe721fa33f
-- title:
--   P2 M Global Theory Cusp Rep Inf Type coord at Emb  c73bf4f55a55: P2 M Global Theory Cusp Rep Inf Type coord at Emb  c73bf4f55a55
-- statement:
--   The P2 M Global Theory Cusp Rep Inf Type coord at Emb  c73bf4f55a55 construction uses the P2 M Global Theory Cusp Rep Inf Type coord at Emb  c73bf4f55a55 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeCharExponentOfInfinityType.lean#L72-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeCharExponentOfInfinityType.lean#L72-L91

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_92.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharExponentOfInfinityType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.InfType
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
omit [NumberField E]
open Classical

theorem P2M_GlobalTheory_CuspRep_InfType_coord_atEmb__c73bf4f55a55 (σ τ : E →+* ℂ) (z : ℂ) : coord σ (atEmb τ z) =
    (if σ = τ then z else 0) + (if σ = ComplexEmbedding.conjugate τ then starRingEnd ℂ z else 0) := by sorry

alias «GlobalTheory».«CuspRep».«InfType».«coord_atEmb'» := P2M_GlobalTheory_CuspRep_InfType_coord_atEmb__c73bf4f55a55
